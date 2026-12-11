import hmac
import http.server
import json
import math
import msvcrt
import os
import random
import secrets
import socketserver
import subprocess
import sys
import threading
import time
import urllib.parse
from collections import deque
from pathlib import Path

import keyring
import requests
from keyring.errors import KeyringError
from PySide6.QtCore import QEvent, QObject, QPoint, QPointF, QRectF, Qt, QTimer, Signal, Slot
from PySide6.QtGui import (QColor, QFont, QFontMetrics, QGuiApplication, QImageReader, QKeySequence, QLinearGradient,
                           QPainter, QPainterPath, QPen, QPolygonF, QShortcut)
from PySide6.QtWidgets import QAbstractItemView, QHBoxLayout, QLineEdit, QPlainTextEdit, QWidget
from qfluentwidgets import (CaptionLabel, InfoBar, InfoBarPosition, LineEdit, MessageBox, PushButton, SwitchButton,
                            getFont, isDarkTheme, themeColor)

MCP_KEYRING_USER = "mcp_token"
MCP_DEFAULT_PORT = 43820
MCP_MAX_BODY = 1024 * 1024
MCP_MAX_QUEUE = 16
MCP_SESSION_TTL = 3600
MCP_IDLE_HIDE_MS = 2300
MCP_PROTOCOLS = ("2025-06-18", "2025-03-26", "2024-11-05")


def clamp(value, low, high):
    return max(low, min(high, value))


def clamp_point(point, rect, margin=18.0):
    left = rect.left() + margin
    right = max(left, rect.right() - margin)
    top = rect.top() + margin
    bottom = max(top, rect.bottom() - margin)
    return QPointF(clamp(point.x(), left, right), clamp(point.y(), top, bottom))


def min_jerk(t):
    t = clamp(t, 0.0, 1.0)
    return t * t * t * (10.0 + t * (-15.0 + 6.0 * t))


def cubic_bezier(p0, p1, p2, p3, u):
    inv = 1.0 - u
    b0 = inv * inv * inv
    b1 = 3.0 * inv * inv * u
    b2 = 3.0 * inv * u * u
    b3 = u * u * u
    return QPointF(
        b0 * p0.x() + b1 * p1.x() + b2 * p2.x() + b3 * p3.x(),
        b0 * p0.y() + b1 * p1.y() + b2 * p2.y() + b3 * p3.y(),
    )


def cubic_tangent(p0, p1, p2, p3, u):
    inv = 1.0 - u
    a = 3.0 * inv * inv
    b = 6.0 * inv * u
    c = 3.0 * u * u
    return QPointF(
        a * (p1.x() - p0.x()) + b * (p2.x() - p1.x()) + c * (p3.x() - p2.x()),
        a * (p1.y() - p0.y()) + b * (p2.y() - p1.y()) + c * (p3.y() - p2.y()),
    )


def make_bezier_controls(p0, p3, bounds, rng):
    dx = p3.x() - p0.x()
    dy = p3.y() - p0.y()
    dist = math.hypot(dx, dy)
    if dist < 5.0:
        p1 = clamp_point(QPointF(p0.x() + 7.0, p0.y() - 9.0), bounds)
        p2 = clamp_point(QPointF(p3.x() - 5.0, p3.y() - 7.0), bounds)
        return p1, p2, 0.22
    tx, ty = dx / dist, dy / dist
    nx, ny = -ty, tx
    mid = QPointF((p0.x() + p3.x()) * 0.5, (p0.y() + p3.y()) * 0.5)
    center = QPointF(bounds.center())
    plus = QPointF(mid.x() + nx * 60.0, mid.y() + ny * 60.0)
    minus = QPointF(mid.x() - nx * 60.0, mid.y() - ny * 60.0)
    d_plus = math.hypot(plus.x() - center.x(), plus.y() - center.y())
    d_minus = math.hypot(minus.x() - center.x(), minus.y() - center.y())
    inward = 1.0 if d_plus <= d_minus else -1.0
    side = inward if rng.random() < 0.76 else -inward
    amp = clamp(dist * rng.uniform(0.19, 0.31), 18.0, 145.0)
    if rng.random() < 0.74:
        s1 = side * rng.uniform(0.85, 1.15)
        s2 = side * rng.uniform(0.55, 0.95)
    else:
        s1 = side * rng.uniform(0.75, 1.05)
        s2 = -side * rng.uniform(0.24, 0.48)
    t1 = rng.uniform(0.24, 0.36)
    t2 = rng.uniform(0.66, 0.78)
    p1 = clamp_point(QPointF(p0.x() + dx * t1 + nx * amp * s1, p0.y() + dy * t1 + ny * amp * s1), bounds)
    p2 = clamp_point(QPointF(p0.x() + dx * t2 + nx * amp * s2, p0.y() + dy * t2 + ny * amp * s2), bounds)
    duration = clamp(0.19 + 0.0175 * math.sqrt(dist), 0.24, 0.78)
    return p1, p2, duration


def draw_star(painter, center, radius, angle_deg, color):
    painter.save()
    painter.translate(center)
    painter.rotate(angle_deg)
    path = QPainterPath()
    inner = radius * 0.34
    for i in range(8):
        r = radius if i % 2 == 0 else inner
        theta = i * math.pi / 4.0
        pt = QPointF(math.cos(theta) * r, math.sin(theta) * r)
        if i == 0:
            path.moveTo(pt)
        else:
            path.lineTo(pt)
    path.closeSubpath()
    painter.setPen(Qt.PenStyle.NoPen)
    painter.setBrush(color)
    painter.drawPath(path)
    painter.restore()


class AiCursorOverlay(QWidget):
    cancelled = Signal()

    def __init__(self, window):
        super().__init__(window)
        self.window = window
        self.rng = random.Random()
        self.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents, True)
        self.setAttribute(Qt.WidgetAttribute.WA_NoSystemBackground, True)
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground, True)
        self.setFocusPolicy(Qt.FocusPolicy.NoFocus)
        self.state = "hidden"
        self.state_start = 0.0
        self.state_duration = 0.36
        self.pos_pt = QPointF(260.0, 140.0)
        self.resting_pos = None
        self.scale = 0.0
        self.angle = 0.0
        self.hop_y = 0.0
        self.press_until = 0.0
        self.press_start = 0.0
        self.wave_until = 0.0
        self.wave_start = 0.0
        self.scroll_dir = 0
        self.badge = ""
        self.trail = deque(maxlen=16)
        self.ripples = []
        self.sparkles = []
        self.drag_pixmap = None
        self.card_pos = QPointF(260.0, 140.0)
        self.card_tilt = 0.0
        self.drop_line = None
        self.last_tick = time.monotonic()

        self.frame_timer = QTimer(self)
        self.frame_timer.setInterval(16)
        self.frame_timer.timeout.connect(self._tick)

        self.idle_timer = QTimer(self)
        self.idle_timer.setSingleShot(True)
        self.idle_timer.setInterval(MCP_IDLE_HIDE_MS)
        self.idle_timer.timeout.connect(self.pop_away)

        self.setGeometry(window.rect())
        window.installEventFilter(self)
        self.hide()

    def eventFilter(self, watched, event):
        if watched is self.window:
            kind = event.type()
            if kind == QEvent.Type.Resize:
                self.setGeometry(self.window.rect())
            elif kind == QEvent.Type.ChildAdded and self.state != "hidden":
                QTimer.singleShot(0, self.raise_)
        return False

    def spawn_sparkles(self, origin, count=6, speed=46.0):
        now = time.monotonic()
        base = self.rng.uniform(0.0, math.tau)
        for i in range(count):
            theta = base + (math.tau * i / count) + self.rng.uniform(-0.22, 0.22)
            v = speed * self.rng.uniform(0.7, 1.25)
            self.sparkles.append({
                "x": origin.x(),
                "y": origin.y(),
                "vx": math.cos(theta) * v,
                "vy": math.sin(theta) * v - 10.0,
                "r": self.rng.uniform(4.2, 6.8),
                "rot": self.rng.uniform(0.0, 90.0),
                "vrot": self.rng.uniform(-160.0, 160.0),
                "t0": now,
                "dur": self.rng.uniform(0.34, 0.50),
            })

    def add_ripple(self, point, max_radius=24.0, duration=0.34):
        self.ripples.append({"pt": QPointF(point), "t0": time.monotonic(), "dur": duration, "max_r": max_radius})

    def _start_frames(self):
        self.setGeometry(self.window.rect())
        if not self.isVisible():
            self.show()
        self.raise_()
        self.last_tick = time.monotonic()
        if not self.frame_timer.isActive():
            self.frame_timer.start()

    def default_spawn(self):
        rect = self.window.rect()
        if self.resting_pos is not None:
            return clamp_point(self.resting_pos, rect, 36.0)
        return clamp_point(QPointF(rect.width() * 0.72, max(88.0, rect.height() * 0.16)), rect, 36.0)

    def ensure_visible(self, spawn_at=None, badge=""):
        self.idle_timer.stop()
        if badge:
            self.badge = badge
        if self.state in ("active", "pop_in"):
            self._start_frames()
            return 0.0
        self.pos_pt = clamp_point(spawn_at or self.default_spawn(), self.window.rect(), 28.0)
        self.card_pos = QPointF(self.pos_pt)
        self.trail.clear()
        self.state = "pop_in"
        self.state_start = time.monotonic()
        self.state_duration = 0.36
        self.scale = 0.01
        self.angle = -22.0
        self.hop_y = 0.0
        self.spawn_sparkles(self.pos_pt, 6, 52.0)
        self.add_ripple(self.pos_pt, 28.0, 0.38)
        self._start_frames()
        return self.state_duration

    def greet(self, label="AI connected"):
        wait = self.ensure_visible(badge=label)
        now = time.monotonic() + wait * 0.65
        self.wave_start = now
        self.wave_until = now + 0.48
        self.schedule_idle()

    def schedule_idle(self, delay_ms=None):
        self.drag_pixmap = None
        self.drop_line = None
        self.scroll_dir = 0
        if self.state != "hidden":
            self.idle_timer.start(self.idle_timer.interval() if delay_ms is None else int(delay_ms))

    def pop_away(self):
        if self.state in ("hidden", "pop_out"):
            return
        self.idle_timer.stop()
        self.resting_pos = QPointF(self.pos_pt)
        self.drag_pixmap = None
        self.drop_line = None
        self.scroll_dir = 0
        self.badge = ""
        self.state = "pop_out"
        self.state_start = time.monotonic()
        self.state_duration = 0.42
        self.spawn_sparkles(self.pos_pt, 7, 56.0)
        self._start_frames()

    def hide_immediately(self):
        self.idle_timer.stop()
        self.frame_timer.stop()
        self.drag_pixmap = None
        self.drop_line = None
        self.scroll_dir = 0
        self.badge = ""
        self.trail.clear()
        self.ripples.clear()
        self.sparkles.clear()
        self.state = "hidden"
        self.hide()

    def move_cursor_sample(self, new_pt, velocity_x=0.0):
        now = time.monotonic()
        self.pos_pt = new_pt
        self.resting_pos = QPointF(new_pt)
        self.trail.append((new_pt.x(), new_pt.y(), now))
        target_angle = clamp(velocity_x * 0.011, -13.0, 13.0)
        self.angle += (target_angle - self.angle) * 0.28

    def trigger_press(self, double=False):
        now = time.monotonic()
        self.press_start = now
        self.press_until = now + (0.28 if double else 0.20)
        self.add_ripple(self.pos_pt, 24.0, 0.32)
        if double:
            QTimer.singleShot(95, lambda: self.state != "hidden" and self.add_ripple(self.pos_pt, 28.0, 0.32))

    def start_drag_visual(self, pixmap):
        self.drag_pixmap = pixmap
        self.card_pos = QPointF(self.pos_pt)
        self.card_tilt = 0.0
        self.trigger_press(False)

    def finish_drag_visual(self):
        if self.drag_pixmap is not None:
            self.spawn_sparkles(self.pos_pt, 5, 42.0)
            self.add_ripple(self.pos_pt, 30.0, 0.36)
        self.drag_pixmap = None
        self.drop_line = None

    def _tick(self):
        now = time.monotonic()
        dt = clamp(now - self.last_tick, 0.001, 0.05)
        self.last_tick = now
        self.raise_()

        if self.state == "pop_in":
            t = (now - self.state_start) / max(0.01, self.state_duration)
            if t >= 1.0:
                self.state = "active"
                self.scale = 1.0
                self.angle = 0.0
                self.hop_y = 0.0
            else:
                if t < 0.56:
                    u = t / 0.56
                    self.scale = 1.24 * math.sin(u * math.pi * 0.5)
                elif t < 0.80:
                    u = (t - 0.56) / 0.24
                    self.scale = 1.24 + (0.93 - 1.24) * (u * u * (3.0 - 2.0 * u))
                else:
                    u = (t - 0.80) / 0.20
                    self.scale = 0.93 + (1.0 - 0.93) * (u * u * (3.0 - 2.0 * u))
                self.angle = -22.0 * (1.0 - t) * math.cos(t * math.pi * 2.2)
                self.hop_y = -6.0 * math.sin(t * math.pi)
        elif self.state == "active":
            self.hop_y = math.sin(now * 3.4) * 1.4
            base_scale = 0.90 if self.drag_pixmap is not None else 1.0
            if now < self.press_until:
                u = clamp((now - self.press_start) / max(0.01, self.press_until - self.press_start), 0.0, 1.0)
                self.scale = base_scale - 0.17 * math.sin(u * math.pi)
            else:
                self.scale += (base_scale - self.scale) * min(1.0, dt * 18.0)
            if self.wave_start <= now < self.wave_until:
                u = (now - self.wave_start) / max(0.01, self.wave_until - self.wave_start)
                self.angle = 16.0 * math.sin(u * math.pi * 4.0) * (1.0 - u)
            else:
                self.angle += (0.0 - self.angle) * min(1.0, dt * 12.0)
        elif self.state == "pop_out":
            t = (now - self.state_start) / max(0.01, self.state_duration)
            if t < 0.34:
                u = t / 0.34
                ease = math.sin(u * math.pi * 0.5)
                self.scale = 1.0 + 0.18 * ease
                self.angle = -16.0 * ease
                self.hop_y = -11.0 * ease
            elif t < 1.0:
                u = (t - 0.34) / 0.66
                inv = 1.0 - u
                self.scale = 1.18 * inv * inv
                self.angle = -16.0 + 46.0 * (u * u)
                self.hop_y = -11.0 * inv + 4.0 * u
            else:
                self.scale = 0.0

        if self.drag_pixmap is not None:
            follow = min(1.0, dt * 20.0)
            vx = (self.pos_pt.x() - self.card_pos.x()) / dt
            self.card_pos = QPointF(
                self.card_pos.x() + (self.pos_pt.x() - self.card_pos.x()) * follow,
                self.card_pos.y() + (self.pos_pt.y() - self.card_pos.y()) * follow,
            )
            target_tilt = clamp(vx * 0.012, -8.0, 8.0)
            self.card_tilt += (target_tilt - self.card_tilt) * min(1.0, dt * 14.0)

        while self.trail and now - self.trail[0][2] > 0.24:
            self.trail.popleft()
        self.ripples = [r for r in self.ripples if now - r["t0"] < r["dur"]]
        alive = []
        for s in self.sparkles:
            if now - s["t0"] < s["dur"]:
                s["x"] += s["vx"] * dt
                s["y"] += s["vy"] * dt
                s["vy"] += 75.0 * dt
                s["rot"] += s["vrot"] * dt
                alive.append(s)
        self.sparkles = alive

        if self.state == "pop_out" and self.scale <= 0.001 and not self.sparkles and not self.ripples:
            self.hide_immediately()
            return
        self.update()

    def paintEvent(self, event):
        if self.state == "hidden":
            return
        now = time.monotonic()
        painter = QPainter(self)
        painter.setRenderHints(QPainter.RenderHint.Antialiasing | QPainter.RenderHint.SmoothPixmapTransform)
        accent = QColor(themeColor())
        if not accent.isValid():
            accent = QColor("#2997ff")
        dark = isDarkTheme()

        if self.drop_line is not None:
            x1, x2, y = self.drop_line
            glow = QColor(accent)
            glow.setAlpha(70)
            painter.setPen(QPen(glow, 6.0, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
            painter.drawLine(QPointF(x1, y), QPointF(x2, y))
            line_col = QColor(accent)
            line_col.setAlpha(235)
            painter.setPen(QPen(line_col, 2.4, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
            painter.drawLine(QPointF(x1, y), QPointF(x2, y))
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(line_col)
            painter.drawEllipse(QPointF(x1, y), 3.6, 3.6)
            painter.drawEllipse(QPointF(x2, y), 3.6, 3.6)

        pts = list(self.trail)
        if len(pts) >= 2:
            for i in range(1, len(pts)):
                x0, y0, _ = pts[i - 1]
                x1, y1, t1 = pts[i]
                age = clamp(1.0 - (now - t1) / 0.24, 0.0, 1.0)
                frac = i / len(pts)
                col = QColor(accent)
                col.setAlpha(round(95 * age * frac))
                pen = QPen(col, 1.5 + 3.2 * frac * age, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap)
                painter.setPen(pen)
                painter.drawLine(QPointF(x0, y0), QPointF(x1, y1))

        for r in self.ripples:
            u = clamp((now - r["t0"]) / max(0.01, r["dur"]), 0.0, 1.0)
            rad = 4.0 + (r["max_r"] - 4.0) * (1.0 - (1.0 - u) ** 2)
            col = QColor(accent)
            col.setAlpha(round(190 * (1.0 - u)))
            painter.setPen(QPen(col, 2.2 * (1.0 - 0.5 * u)))
            painter.setBrush(Qt.BrushStyle.NoBrush)
            painter.drawEllipse(r["pt"], rad, rad)

        if self.drag_pixmap is not None and not self.drag_pixmap.isNull():
            painter.save()
            painter.translate(self.card_pos.x() + 6.0, self.card_pos.y() + 8.0)
            painter.rotate(self.card_tilt)
            painter.setOpacity(0.94)
            painter.drawPixmap(QPointF(0.0, 0.0), self.drag_pixmap)
            painter.restore()

        for s in self.sparkles:
            u = clamp((now - s["t0"]) / max(0.01, s["dur"]), 0.0, 1.0)
            col = QColor(accent).lighter(125 if dark else 110)
            col.setAlpha(round(235 * (1.0 - u * u)))
            draw_star(painter, QPointF(s["x"], s["y"]), s["r"] * (1.0 - 0.45 * u), s["rot"], col)

        tip_pt = QPointF(self.pos_pt.x(), self.pos_pt.y() + self.hop_y)
        if self.scale > 0.01:
            painter.save()
            painter.translate(tip_pt)
            painter.rotate(self.angle)
            painter.scale(self.scale, self.scale)

            arrow = QPainterPath()
            arrow.moveTo(0.0, 0.0)
            arrow.lineTo(0.0, 21.5)
            arrow.lineTo(5.6, 16.6)
            arrow.lineTo(9.4, 24.4)
            arrow.lineTo(12.8, 22.8)
            arrow.lineTo(9.0, 15.1)
            arrow.lineTo(15.8, 14.6)
            arrow.closeSubpath()

            painter.save()
            painter.translate(1.4, 2.4)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(QColor(0, 0, 0, 72 if dark else 52))
            painter.drawPath(arrow)
            painter.restore()

            grad = QLinearGradient(0.0, 0.0, 15.0, 23.0)
            grad.setColorAt(0.0, accent.lighter(122))
            grad.setColorAt(1.0, accent.darker(110))
            border = QColor(255, 255, 255, 245) if dark else QColor(255, 255, 255, 250)
            painter.setPen(QPen(border, 2.2, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            painter.setBrush(grad)
            painter.drawPath(arrow)

            spark_col = QColor(255, 255, 255, 235)
            draw_star(painter, QPointF(16.5, 5.0), 4.0, now * 55.0, spark_col)
            painter.restore()

        if self.scroll_dir and self.scale > 0.3:
            bob = math.sin(now * 16.0) * 2.5 * self.scroll_dir
            cx, cy = tip_pt.x() + 22.0, tip_pt.y() + 6.0 + bob
            col = QColor(accent)
            col.setAlpha(220)
            painter.setPen(QPen(col, 2.0, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
            d = 4.0 if self.scroll_dir > 0 else -4.0
            painter.drawPolyline(QPolygonF([QPointF(cx - 4.0, cy - d * 0.6), QPointF(cx, cy + d * 0.6), QPointF(cx + 4.0, cy - d * 0.6)]))

        if self.badge and self.scale > 0.45:
            font = getFont(11, QFont.Weight.DemiBold)
            metrics = QFontMetrics(font)
            text = metrics.elidedText(self.badge, Qt.TextElideMode.ElideRight, 190)
            tw = metrics.horizontalAdvance(text)
            pw, ph = tw + 22, 24
            px = tip_pt.x() + 18.0
            py = tip_pt.y() + 20.0
            if px + pw > self.width() - 10:
                px = max(10.0, tip_pt.x() - pw - 8.0)
            if py + ph > self.height() - 10:
                py = max(10.0, tip_pt.y() - ph - 8.0)
            pill = QRectF(px, py, pw, ph)
            painter.save()
            painter.setOpacity(clamp((self.scale - 0.45) / 0.55, 0.0, 1.0))
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(QColor(0, 0, 0, 55 if dark else 30))
            painter.drawRoundedRect(pill.translated(0.0, 2.0), 12.0, 12.0)
            bg = QColor(34, 34, 38, 232) if dark else QColor(252, 252, 254, 238)
            edge = QColor(255, 255, 255, 36) if dark else QColor(0, 0, 0, 26)
            painter.setPen(QPen(edge, 1.0))
            painter.setBrush(bg)
            painter.drawRoundedRect(pill, 12.0, 12.0)
            dot = QColor(accent)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(dot)
            painter.drawEllipse(QPointF(pill.left() + 9.5, pill.center().y()), 3.0, 3.0)
            painter.setFont(font)
            painter.setPen(QColor(255, 255, 255, 235) if dark else QColor(20, 20, 24, 230))
            painter.drawText(QRectF(pill.left() + 16.0, pill.top(), tw + 4.0, ph),
                             Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter, text)
            painter.restore()


class ToolCancelled(Exception):
    pass


class ToolError(Exception):
    pass


class Choreographer(QObject):
    enqueued = Signal()
    status_changed = Signal(bool, str)

    def __init__(self, window, overlay):
        super().__init__(window)
        self.window = window
        self.overlay = overlay
        self.pending = deque()
        self.lock = threading.Lock()
        self.current = None
        self.step_timer = QTimer(self)
        self.step_timer.setSingleShot(True)
        self.step_timer.timeout.connect(self._advance)
        self.motion_timer = QTimer(self)
        self.motion_timer.setInterval(16)
        self.motion_timer.timeout.connect(self._tick_motion)
        self.motion = None
        self.enqueued.connect(self._pump)

    def queue_size(self):
        with self.lock:
            return len(self.pending) + (1 if self.current is not None else 0)

    def submit_sync(self, label, build_gen, timeout=90.0):
        done = threading.Event()
        box = {"value": None, "error": None}
        task = {"label": label, "build": build_gen, "done": done, "box": box, "cleanups": [], "cancelled": False}
        with self.lock:
            if len(self.pending) >= MCP_MAX_QUEUE:
                raise ToolError("Too many queued AI actions. Wait a moment and try again.")
            self.pending.append(task)
        self.enqueued.emit()
        if not done.wait(timeout):
            task["cancelled"] = True
            raise ToolError("The action timed out waiting for the app.")
        if box["error"] is not None:
            raise box["error"]
        return box["value"]

    def run_local(self, label, build_gen):
        done = threading.Event()
        task = {"label": label, "build": build_gen, "done": done, "box": {"value": None, "error": None},
                "cleanups": [], "cancelled": False}
        with self.lock:
            self.pending.append(task)
        self._pump()

    def cancel_all(self):
        with self.lock:
            queued = list(self.pending)
            self.pending.clear()
        for task in queued:
            task["box"]["error"] = ToolCancelled("Stopped by user.")
            task["done"].set()
        if self.current is not None:
            self.current["cancelled"] = True
            self._finish_current(error=ToolCancelled("Stopped by user."))
        self.overlay.pop_away()

    def add_cleanup(self, fn):
        if self.current is not None:
            self.current["cleanups"].append(fn)

    def widget_point(self, widget, offset=None, jitter=2.0):
        rect = widget.rect()
        if offset is None:
            cx, cy = rect.width() * 0.5, rect.height() * 0.5
            if jitter > 0 and rect.width() > 14 and rect.height() > 14:
                cx += self.overlay.rng.uniform(-jitter, jitter)
                cy += self.overlay.rng.uniform(-jitter, jitter)
            pt = QPointF(cx, cy)
        else:
            pt = QPointF(offset)
        mapped = widget.mapTo(self.window, QPoint(round(pt.x()), round(pt.y())))
        return clamp_point(QPointF(mapped), self.window.rect(), 8.0)

    def view_index_point(self, view, index, x_ratio=0.36):
        rect = view.visualRect(index)
        if not rect.isValid():
            return self.widget_point(view.viewport())
        px = rect.left() + max(14.0, min(rect.width() - 14.0, rect.width() * x_ratio))
        py = rect.center().y()
        mapped = view.viewport().mapTo(self.window, QPoint(round(px), round(py)))
        return clamp_point(QPointF(mapped), self.window.rect(), 8.0)

    @Slot()
    def _pump(self):
        if self.current is not None:
            return
        with self.lock:
            if not self.pending:
                self.status_changed.emit(False, "")
                self.overlay.schedule_idle()
                return
            task = self.pending.popleft()
        if task["cancelled"]:
            task["box"]["error"] = ToolCancelled("Stopped by user.")
            task["done"].set()
            self._pump()
            return
        self.current = task
        self.status_changed.emit(True, task["label"])
        if self.window.isMinimized():
            self.window.showNormal()
        wait = self.overlay.ensure_visible(badge=task["label"])
        try:
            task["gen"] = task["build"](self)
        except Exception as exc:
            self._finish_current(error=exc)
            return
        self._schedule(round(wait * 1000) if wait > 0 else 0)

    def _schedule(self, delay_ms=0):
        self.step_timer.start(max(0, int(delay_ms)))

    def _finish_current(self, value=None, error=None):
        self.step_timer.stop()
        self.motion_timer.stop()
        self.motion = None
        task, self.current = self.current, None
        if task is None:
            return
        self.overlay.finish_drag_visual()
        self.overlay.scroll_dir = 0
        for fn in reversed(task["cleanups"]):
            try:
                fn()
            except Exception:
                pass
        task["cleanups"].clear()
        if error is not None:
            task["box"]["error"] = error
        else:
            task["box"]["value"] = value
        task["done"].set()
        QTimer.singleShot(0, self._pump)

    @Slot()
    def _advance(self):
        task = self.current
        if task is None:
            return
        if task["cancelled"]:
            self._finish_current(error=ToolCancelled("Stopped by user."))
            return
        gen = task.get("gen")
        if gen is None:
            self._finish_current(value=None)
            return
        send_val = task.pop("send_val", None)
        try:
            cmd = gen.send(send_val)
        except StopIteration as stop:
            self._finish_current(value=stop.value)
            return
        except Exception as exc:
            self._finish_current(error=exc)
            return
        self._execute_cmd(cmd)

    def _execute_cmd(self, cmd):
        if not isinstance(cmd, tuple) or not cmd:
            self._schedule(0)
            return
        op = cmd[0]
        if op == "pause":
            self._schedule(round(float(cmd[1]) * 1000))
            return
        if op == "badge":
            self.overlay.badge = str(cmd[1] or "")
            self.overlay.update()
            self._schedule(0)
            return
        if op == "move":
            target = QPointF(cmd[1])
            duration = cmd[2] if len(cmd) > 2 else None
            badge = cmd[3] if len(cmd) > 3 else None
            if badge is not None:
                self.overlay.badge = badge
            p0 = QPointF(self.overlay.pos_pt)
            p1, p2, auto_dur = make_bezier_controls(p0, target, self.window.rect(), self.overlay.rng)
            dur = float(duration) if duration is not None else auto_dur
            self.motion = {"kind": "bezier", "p0": p0, "p1": p1, "p2": p2, "p3": target,
                           "t0": time.monotonic(), "dur": max(0.08, dur), "on_move": None, "on_done": None}
            self.motion_timer.start()
            return
        if op == "press":
            double = bool(cmd[1]) if len(cmd) > 1 else False
            self.overlay.trigger_press(double=double)
            self._schedule(110 if not double else 180)
            return
        if op == "scroll_view":
            view, index = cmd[1], cmd[2]
            rect = view.visualRect(index)
            vp = view.viewport().rect().adjusted(0, 10, 0, -10)
            if rect.isValid() and vp.contains(rect.center()):
                self.current["send_val"] = self.view_index_point(view, index)
                self._schedule(0)
                return
            bar = view.verticalScrollBar()
            v0 = bar.value()
            view.scrollTo(index, QAbstractItemView.ScrollHint.PositionAtCenter)
            v1 = bar.value()
            if abs(v1 - v0) <= 2:
                self.current["send_val"] = self.view_index_point(view, index)
                self._schedule(0)
                return
            bar.setValue(v0)
            self.overlay.scroll_dir = 1 if v1 > v0 else -1
            self.motion = {"kind": "scroll", "bar": bar, "view": view, "index": index,
                           "v0": v0, "v1": v1, "t0": time.monotonic(), "dur": 0.24}
            self.motion_timer.start()
            return
        if op == "type":
            widget, text, clear_first = cmd[1], str(cmd[2]), bool(cmd[3]) if len(cmd) > 3 else True
            widget.setFocus()
            if clear_first:
                if isinstance(widget, QPlainTextEdit):
                    widget.clear()
                elif hasattr(widget, "clear"):
                    widget.clear()
            if not text:
                self._schedule(40)
                return
            step = max(1, math.ceil(len(text) / 18))
            self.motion = {"kind": "type", "widget": widget, "text": text, "pos": 0, "step": step,
                           "last": 0.0, "interval": 0.022}
            self.motion_timer.start()
            return
        if op == "drag":
            start_pt, end_pt, pixmap, on_move, on_drop = cmd[1], cmd[2], cmd[3], cmd[4], cmd[5]
            p0 = QPointF(start_pt)
            p1, p2, base_dur = make_bezier_controls(p0, end_pt, self.window.rect(), self.overlay.rng)
            dist = math.hypot(end_pt.x() - p0.x(), end_pt.y() - p0.y())
            dur = max(base_dur, clamp(0.34 + 0.022 * math.sqrt(dist), 0.44, 1.05))
            self.overlay.start_drag_visual(pixmap)
            self.motion = {"kind": "drag", "phase": "hold", "p0": p0, "p1": p1, "p2": p2, "p3": QPointF(end_pt),
                           "t0": time.monotonic(), "dur": dur, "on_move": on_move, "on_drop": on_drop}
            self.motion_timer.start()
            return
        if op == "slider":
            slider, target_val, commit_fn = cmd[1], int(cmd[2]), cmd[3] if len(cmd) > 3 else None
            v0 = slider.value()
            low, high = slider.minimum(), slider.maximum()
            span = max(1, high - low)
            p0 = self.widget_point(slider.handle if hasattr(slider, "handle") else slider, jitter=0.0)
            s_left = slider.mapTo(self.window, QPoint(11, slider.height() // 2)).x()
            s_right = slider.mapTo(self.window, QPoint(max(12, slider.width() - 11), slider.height() // 2)).x()
            tx = s_left + (s_right - s_left) * clamp((target_val - low) / span, 0.0, 1.0)
            p3 = clamp_point(QPointF(tx, p0.y()), self.window.rect(), 8.0)
            self.overlay.trigger_press(False)
            self.motion = {"kind": "slider", "slider": slider, "v0": v0, "v1": target_val,
                           "p0": p0, "p3": p3, "t0": time.monotonic(), "dur": 0.28, "commit": commit_fn}
            self.motion_timer.start()
            return
        if op == "wait_until":
            predicate = cmd[1]
            timeout = float(cmd[2]) if len(cmd) > 2 else 25.0
            self.motion = {"kind": "wait", "pred": predicate, "deadline": time.monotonic() + timeout}
            self.motion_timer.start()
            return
        self._schedule(0)

    @Slot()
    def _tick_motion(self):
        task = self.current
        m = self.motion
        if task is None or m is None:
            self.motion_timer.stop()
            return
        if task["cancelled"]:
            self._finish_current(error=ToolCancelled("Stopped by user."))
            return
        now = time.monotonic()
        kind = m["kind"]

        if kind == "bezier":
            raw = (now - m["t0"]) / m["dur"]
            t = clamp(raw, 0.0, 1.0)
            u = min_jerk(t)
            pt = cubic_bezier(m["p0"], m["p1"], m["p2"], m["p3"], u)
            tan = cubic_tangent(m["p0"], m["p1"], m["p2"], m["p3"], u)
            self.overlay.move_cursor_sample(pt, tan.x() / max(0.1, m["dur"]))
            if raw >= 1.0:
                self.motion_timer.stop()
                self.motion = None
                self._schedule(20)
            return

        if kind == "scroll":
            raw = (now - m["t0"]) / m["dur"]
            t = clamp(raw, 0.0, 1.0)
            u = min_jerk(t)
            m["bar"].setValue(round(m["v0"] + (m["v1"] - m["v0"]) * u))
            if raw >= 1.0:
                self.overlay.scroll_dir = 0
                m["view"].scrollTo(m["index"], QAbstractItemView.ScrollHint.EnsureVisible)
                self.current["send_val"] = self.view_index_point(m["view"], m["index"])
                self.motion_timer.stop()
                self.motion = None
                self._schedule(35)
            return

        if kind == "type":
            if now - m["last"] < m["interval"]:
                return
            m["last"] = now
            nxt = min(len(m["text"]), m["pos"] + m["step"])
            m["pos"] = nxt
            sub = m["text"][:nxt]
            w = m["widget"]
            if isinstance(w, QPlainTextEdit):
                w.setPlainText(sub)
                cursor = w.textCursor()
                cursor.movePosition(cursor.MoveOperation.End)
                w.setTextCursor(cursor)
            else:
                w.setText(sub)
            if nxt >= len(m["text"]):
                self.motion_timer.stop()
                self.motion = None
                self._schedule(70)
            return

        if kind == "drag":
            if m["phase"] == "hold":
                if now - m["t0"] >= 0.13:
                    m["phase"] = "move"
                    m["t0"] = now
                return
            if m["phase"] == "move":
                raw = (now - m["t0"]) / m["dur"]
                t = clamp(raw, 0.0, 1.0)
                u = min_jerk(t)
                pt = cubic_bezier(m["p0"], m["p1"], m["p2"], m["p3"], u)
                tan = cubic_tangent(m["p0"], m["p1"], m["p2"], m["p3"], u)
                self.overlay.move_cursor_sample(pt, tan.x() / max(0.1, m["dur"]))
                if m["on_move"]:
                    m["on_move"](pt, u)
                if raw >= 1.0:
                    m["phase"] = "hover"
                    m["t0"] = now
                return
            if m["phase"] == "hover":
                if now - m["t0"] >= 0.11:
                    self.overlay.finish_drag_visual()
                    self.motion_timer.stop()
                    self.motion = None
                    if m["on_drop"]:
                        m["on_drop"]()
                    self._schedule(130)
                return

        if kind == "slider":
            raw = (now - m["t0"]) / m["dur"]
            t = clamp(raw, 0.0, 1.0)
            u = min_jerk(t)
            pt = QPointF(m["p0"].x() + (m["p3"].x() - m["p0"].x()) * u,
                         m["p0"].y() - 5.0 * math.sin(u * math.pi))
            self.overlay.move_cursor_sample(pt, (m["p3"].x() - m["p0"].x()) / m["dur"])
            val = round(m["v0"] + (m["v1"] - m["v0"]) * u)
            m["slider"].setValue(val)
            if raw >= 1.0:
                m["slider"].setValue(m["v1"])
                if m["commit"]:
                    m["commit"](m["v1"])
                self.motion_timer.stop()
                self.motion = None
                self._schedule(90)
            return

        if kind == "wait":
            try:
                ready = bool(m["pred"]())
            except Exception as exc:
                self._finish_current(error=exc)
                return
            if ready:
                self.current["send_val"] = True
                self.motion_timer.stop()
                self.motion = None
                self._schedule(20)
            elif now >= m["deadline"]:
                self.current["send_val"] = False
                self.motion_timer.stop()
                self.motion = None
                self._schedule(20)


class McpSecurity:
    def __init__(self, app_name):
        self.app_name = app_name
        self.lock = threading.Lock()
        self.sessions = {}
        self.failures = deque()
        self._token = None

    def token(self):
        with self.lock:
            if self._token:
                return self._token
            saved = None
            try:
                saved = keyring.get_password(self.app_name, MCP_KEYRING_USER)
            except KeyringError:
                saved = None
            if not saved or len(saved) < 32:
                saved = secrets.token_urlsafe(32)
                try:
                    keyring.set_password(self.app_name, MCP_KEYRING_USER, saved)
                except KeyringError:
                    pass
            self._token = saved
            return saved

    def rotate_token(self):
        fresh = secrets.token_urlsafe(32)
        with self.lock:
            self._token = fresh
            self.sessions.clear()
            try:
                keyring.set_password(self.app_name, MCP_KEYRING_USER, fresh)
            except KeyringError:
                pass
        return fresh

    def clear_sessions(self):
        with self.lock:
            self.sessions.clear()

    def _prune(self, now):
        while self.failures and now - self.failures[0] > 60.0:
            self.failures.popleft()
        expired = [sid for sid, meta in self.sessions.items() if now - meta["last_seen"] > MCP_SESSION_TTL]
        for sid in expired:
            del self.sessions[sid]

    def verify_headers(self, headers, port):
        now = time.monotonic()
        host = (headers.get("Host") or "").strip().lower()
        allowed_hosts = {f"127.0.0.1:{port}", f"localhost:{port}", "127.0.0.1", "localhost"}
        if host not in allowed_hosts:
            return 403, "Invalid Host header."
        origin = (headers.get("Origin") or "").strip()
        if origin:
            return 403, "Browser Origin requests are not allowed."
        if headers.get("Sec-Fetch-Site") or headers.get("Sec-Fetch-Mode"):
            return 403, "Browser fetch requests are not allowed."
        with self.lock:
            self._prune(now)
            if len(self.failures) >= 8:
                return 429, "Too many failed authentication attempts. Try again in a minute."
        auth = headers.get("Authorization") or ""
        if not auth.startswith("Bearer "):
            with self.lock:
                self.failures.append(now)
            return 401, "Missing Bearer token."
        provided = auth[7:].strip()
        expected = self.token()
        if not provided or not hmac.compare_digest(provided.encode("utf-8"), expected.encode("utf-8")):
            with self.lock:
                self.failures.append(now)
            return 401, "Invalid Bearer token."
        return 200, ""

    def create_session(self, protocol, client_name):
        now = time.monotonic()
        sid = secrets.token_urlsafe(24)
        with self.lock:
            self._prune(now)
            if len(self.sessions) >= 32:
                oldest = min(self.sessions, key=lambda k: self.sessions[k]["last_seen"])
                del self.sessions[oldest]
            self.sessions[sid] = {"created": now, "last_seen": now, "protocol": protocol, "client": client_name}
        return sid

    def check_session(self, sid):
        if not sid:
            return True
        now = time.monotonic()
        with self.lock:
            self._prune(now)
            meta = self.sessions.get(sid)
            if meta is None:
                return False
            meta["last_seen"] = now
            return True

    def remove_session(self, sid):
        if sid:
            with self.lock:
                self.sessions.pop(sid, None)


class _McpTcpServer(socketserver.ThreadingMixIn, http.server.HTTPServer):
    allow_reuse_address = False
    daemon_threads = True


class _McpHttpHandler(http.server.BaseHTTPRequestHandler):
    timeout = 10
    protocol_version = "HTTP/1.1"

    def log_message(self, *args):
        pass

    def _send_bytes(self, status, body, content_type="application/json; charset=utf-8", extra_headers=None):
        self.send_response(status)
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Connection", "close")
        if body:
            self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        for key, val in (extra_headers or {}).items():
            self.send_header(key, val)
        self.end_headers()
        if body:
            self.wfile.write(body)
        self.close_connection = True

    def _send_json(self, status, payload, extra_headers=None):
        raw = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self._send_bytes(status, raw, extra_headers=extra_headers)

    def _auth_or_reject(self):
        if self.client_address[0] != "127.0.0.1":
            self._send_json(403, {"error": "Loopback connections only."})
            return False
        path = urllib.parse.urlsplit(self.path).path
        if path != "/mcp":
            self._send_json(404, {"error": "Not found."})
            return False
        code, message = self.server.mcp_host.security.verify_headers(self.headers, self.server.server_port)
        if code != 200:
            headers = {"WWW-Authenticate": 'Bearer realm="Simple Playlist Manager MCP"'} if code == 401 else None
            self._send_json(code, {"error": message}, extra_headers=headers)
            return False
        return True

    def do_OPTIONS(self):
        self._send_bytes(403, b"")

    def do_GET(self):
        if not self._auth_or_reject():
            return
        self._send_bytes(405, b"", extra_headers={"Allow": "POST, DELETE"})

    def do_DELETE(self):
        if not self._auth_or_reject():
            return
        sid = (self.headers.get("Mcp-Session-Id") or "").strip()
        self.server.mcp_host.security.remove_session(sid)
        self._send_bytes(204, b"")

    def do_POST(self):
        if not self._auth_or_reject():
            return
        if self.headers.get("Transfer-Encoding"):
            self._send_json(400, {"error": "Chunked Transfer-Encoding is not supported."})
            return
        ctype = (self.headers.get("Content-Type") or "").split(";")[0].strip().lower()
        if ctype != "application/json":
            self._send_json(415, {"error": "Content-Type must be application/json."})
            return
        raw_len = self.headers.get("Content-Length")
        try:
            length = int(raw_len)
        except (TypeError, ValueError):
            self._send_json(411, {"error": "Valid Content-Length required."})
            return
        if length <= 0 or length > MCP_MAX_BODY:
            self._send_json(413 if length > MCP_MAX_BODY else 400, {"error": "Invalid payload size."})
            return
        try:
            raw = self.rfile.read(length)
            payload = json.loads(raw.decode("utf-8"))
        except Exception:
            self._send_json(400, {"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": "Parse error"}})
            return

        host = self.server.mcp_host
        sid = (self.headers.get("Mcp-Session-Id") or "").strip()

        if isinstance(payload, list):
            if not payload:
                self._send_json(400, {"jsonrpc": "2.0", "id": None,
                                      "error": {"code": -32600, "message": "Invalid Request"}})
                return
            responses = []
            new_sid = None
            for item in payload:
                resp, created_sid, status = host.handle_rpc(item, sid)
                if status == 404:
                    self._send_json(404, resp)
                    return
                if created_sid:
                    new_sid = created_sid
                    sid = created_sid
                if resp is not None:
                    responses.append(resp)
            headers = {"Mcp-Session-Id": new_sid} if new_sid else None
            if not responses:
                self._send_bytes(202, b"", extra_headers=headers)
            else:
                self._send_json(200, responses, extra_headers=headers)
            return

        resp, created_sid, status = host.handle_rpc(payload, sid)
        headers = {"Mcp-Session-Id": created_sid} if created_sid else None
        if resp is None:
            self._send_bytes(202, b"", extra_headers=headers)
        else:
            self._send_json(status, resp, extra_headers=headers)


class McpServerHost(QObject):
    client_connected = Signal(str)

    def __init__(self, app_name, store, security, controller):
        super().__init__()
        self.app_name = app_name
        self.store = store
        self.security = security
        self.controller = controller
        self.httpd = None
        self.thread = None
        self.port = 0
        self.endpoint_path = store.root / "mcp.json"
        self.lock = threading.Lock()

    def running(self):
        return self.httpd is not None

    def url(self):
        return f"http://127.0.0.1:{self.port}/mcp" if self.httpd and self.port else ""

    def start(self, preferred_port=None):
        with self.lock:
            if self.httpd is not None:
                return self.port
            self.security.token()
            base = int(preferred_port or self.store.get("mcp_port") or MCP_DEFAULT_PORT)
            candidates = [base] + [p for p in range(MCP_DEFAULT_PORT, MCP_DEFAULT_PORT + 25) if p != base] + [0]
            server = None
            for candidate in candidates:
                try:
                    server = _McpTcpServer(("127.0.0.1", candidate), _McpHttpHandler)
                    break
                except OSError:
                    continue
            if server is None:
                raise RuntimeError("Could not bind a localhost port for the MCP server.")
            server.mcp_host = self
            self.httpd = server
            self.port = server.server_port
            self.store.set(mcp_port=self.port)
            self._write_endpoint()
            self.thread = threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.25}, daemon=True)
            self.thread.start()
            return self.port

    def stop(self):
        with self.lock:
            server, self.httpd = self.httpd, None
            self.port = 0
            self._remove_endpoint()
            self.security.clear_sessions()
        if server is not None:
            try:
                server.shutdown()
                server.server_close()
            except OSError:
                pass

    def _write_endpoint(self):
        tmp = self.endpoint_path.with_name(f"mcp.json.{os.getpid()}.{secrets.token_hex(4)}.tmp")
        try:
            data = {"host": "127.0.0.1", "port": self.port, "pid": os.getpid()}
            tmp.write_text(json.dumps(data), "utf-8")
            for attempt in range(10):
                try:
                    os.replace(tmp, self.endpoint_path)
                    return
                except PermissionError:
                    if attempt == 9:
                        raise
                except OSError as error:
                    if getattr(error, "winerror", 0) not in (5, 32) or attempt == 9:
                        raise
                time.sleep(0.02 * (attempt + 1))
        except OSError:
            tmp.unlink(missing_ok=True)

    def _remove_endpoint(self):
        try:
            if self.endpoint_path.exists():
                info = json.loads(self.endpoint_path.read_text("utf-8"))
                if info.get("pid") == os.getpid():
                    self.endpoint_path.unlink(missing_ok=True)
        except (OSError, ValueError):
            pass

    @staticmethod
    def _rpc_error(req_id, code, message):
        return {"jsonrpc": "2.0", "id": req_id, "error": {"code": code, "message": message}}

    def handle_rpc(self, msg, sid):
        if not isinstance(msg, dict) or msg.get("jsonrpc") != "2.0":
            return self._rpc_error(msg.get("id") if isinstance(msg, dict) else None, -32600, "Invalid Request"), None, 400
        method = msg.get("method")
        has_id = "id" in msg
        req_id = msg.get("id")
        params = msg.get("params")
        if params is None:
            params = {}
        if not isinstance(method, str) or not isinstance(params, dict):
            return self._rpc_error(req_id, -32600, "Invalid Request"), None, 400

        if method == "initialize":
            wanted = str(params.get("protocolVersion") or "")
            protocol = wanted if wanted in MCP_PROTOCOLS else MCP_PROTOCOLS[1]
            client_info = params.get("clientInfo") if isinstance(params.get("clientInfo"), dict) else {}
            client_name = str(client_info.get("name") or "AI model")[:60]
            new_sid = self.security.create_session(protocol, client_name)
            self.client_connected.emit(client_name)
            result = {
                "protocolVersion": protocol,
                "capabilities": {
                    "tools": {"listChanged": False},
                    "resources": {"listChanged": False},
                    "prompts": {"listChanged": False},
                },
                "serverInfo": {"name": "simple-playlist-manager", "version": "1.1.0"},
                "instructions": (
                    "Controls Simple Playlist Manager on Windows with a rendered Bezier mouse cursor. "
                    "Inspect current state with get_app_state or list_playlists before editing playlists."
                ),
            }
            return {"jsonrpc": "2.0", "id": req_id, "result": result}, new_sid, 200

        if sid and not self.security.check_session(sid):
            return self._rpc_error(req_id, -32001, "Unknown or expired MCP session."), None, 404

        if not has_id:
            if method == "notifications/cancelled":
                self.controller.choreo.cancel_all()
            return None, None, 202

        if method == "ping":
            return {"jsonrpc": "2.0", "id": req_id, "result": {}}, None, 200

        if method == "tools/list":
            return {"jsonrpc": "2.0", "id": req_id, "result": {"tools": self.controller.tool_schemas()}}, None, 200

        if method == "tools/call":
            name = params.get("name")
            arguments = params.get("arguments") or {}
            if not isinstance(name, str) or not isinstance(arguments, dict):
                return self._rpc_error(req_id, -32602, "Invalid tool call parameters."), None, 200
            if not self.controller.has_tool(name):
                return self._rpc_error(req_id, -32602, f"Unknown tool: {name}"), None, 200
            try:
                out = self.controller.invoke_tool(name, arguments)
                payload = {
                    "content": [{"type": "text", "text": json.dumps(out, ensure_ascii=False, indent=2)}],
                    "structuredContent": out,
                    "isError": False,
                }
            except Exception as exc:
                payload = {
                    "content": [{"type": "text", "text": str(exc)}],
                    "isError": True,
                }
            return {"jsonrpc": "2.0", "id": req_id, "result": payload}, None, 200

        if method == "resources/list":
            return {"jsonrpc": "2.0", "id": req_id, "result": {"resources": self.controller.resource_schemas()}}, None, 200

        if method == "resources/read":
            uri = str(params.get("uri") or "")
            try:
                data = self.controller.read_resource(uri)
            except KeyError:
                return self._rpc_error(req_id, -32602, f"Unknown resource URI: {uri}"), None, 200
            except Exception as exc:
                return self._rpc_error(req_id, -32603, str(exc)), None, 200
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "contents": [{
                        "uri": uri,
                        "mimeType": "application/json",
                        "text": json.dumps(data, ensure_ascii=False, indent=2),
                    }]
                },
            }, None, 200

        if method == "prompts/list":
            return {"jsonrpc": "2.0", "id": req_id, "result": {"prompts": self.controller.prompt_schemas()}}, None, 200

        if method == "prompts/get":
            pname = str(params.get("name") or "")
            pargs = params.get("arguments") or {}
            prompt = self.controller.get_prompt(pname, pargs if isinstance(pargs, dict) else {})
            if prompt is None:
                return self._rpc_error(req_id, -32602, f"Unknown prompt: {pname}"), None, 200
            return {"jsonrpc": "2.0", "id": req_id, "result": prompt}, None, 200

        return self._rpc_error(req_id, -32601, f"Method not found: {method}"), None, 200


def _appdata_root(app_name):
    base = os.environ.get("APPDATA")
    if base:
        return Path(base) / app_name
    return Path.home() / "AppData" / "Roaming" / app_name


def _probe_mcp_endpoint(port, token):
    if not port or not token:
        return False
    try:
        r = requests.post(
            f"http://127.0.0.1:{port}/mcp",
            headers={
                "Authorization": f"Bearer {token}",
                "Content-Type": "application/json",
                "Host": f"127.0.0.1:{port}",
            },
            data=b'{"jsonrpc":"2.0","id":0,"method":"ping","params":{}}',
            timeout=1.5,
        )
        return r.status_code == 200
    except requests.RequestException:
        return False


def _mcp_enabled_setting(app_name):
    try:
        data = json.loads((_appdata_root(app_name) / "settings.json").read_text("utf-8"))
    except (OSError, ValueError):
        return False
    return isinstance(data, dict) and data.get("mcp_enabled") is True


def _ensure_gui_endpoint(app_name, launch_cmd, allow_launch=True):
    root = _appdata_root(app_name)
    endpoint_file = root / "mcp.json"

    def read_state():
        port = 0
        try:
            info = json.loads(endpoint_file.read_text("utf-8"))
            port = int(info.get("port") or 0)
        except (OSError, ValueError, TypeError):
            port = 0
        try:
            token = keyring.get_password(app_name, MCP_KEYRING_USER)
        except KeyringError:
            token = None
        return port, token

    port, token = read_state()
    if _probe_mcp_endpoint(port, token):
        return port, token
    if not allow_launch:
        return 0, None

    flags = 0
    if sys.platform == "win32":
        flags = subprocess.DETACHED_PROCESS | subprocess.CREATE_NEW_PROCESS_GROUP
    try:
        subprocess.Popen(launch_cmd, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                         stderr=subprocess.DEVNULL, creationflags=flags, close_fds=True)
    except OSError:
        pass

    deadline = time.monotonic() + 18.0
    while time.monotonic() < deadline:
        time.sleep(0.3)
        port, token = read_state()
        if _probe_mcp_endpoint(port, token):
            return port, token
    return 0, None


def run_mcp_stdio(app_name, script_path):
    if sys.platform == "win32":
        for fd in (0, 1):
            try:
                msvcrt.setmode(fd, os.O_BINARY)
            except OSError:
                pass
    reader = os.fdopen(0, "rb", closefd=False)
    writer = os.fdopen(1, "wb", closefd=False)
    launch_cmd = [sys.executable] if getattr(sys, "frozen", False) else [sys.executable, str(script_path)]
    session = requests.Session()
    mcp_sid = None
    port, token = 0, None
    launched = False

    def write_msg(obj):
        line = (json.dumps(obj, ensure_ascii=False) + "\n").encode("utf-8")
        writer.write(line)
        writer.flush()

    while True:
        raw_line = reader.readline()
        if not raw_line:
            break
        line = raw_line.strip()
        if not line:
            continue
        try:
            msg = json.loads(line.decode("utf-8"))
        except Exception:
            write_msg({"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": "Parse error"}})
            continue

        has_id = isinstance(msg, dict) and "id" in msg
        req_id = msg.get("id") if isinstance(msg, dict) else None
        enabled = True
        if not port or not token:
            enabled = _mcp_enabled_setting(app_name)
            if enabled:
                port, token = _ensure_gui_endpoint(app_name, launch_cmd, not launched)
                launched = True
        if not port or not token:
            if has_id:
                message = ("Simple Playlist Manager is not running. Open it and try again." if enabled else
                           "AI control is off. In Simple Playlist Manager, open Account > AI control (MCP) "
                           "and turn on Enable MCP server.")
                write_msg({"jsonrpc": "2.0", "id": req_id, "error": {"code": -32000, "message": message}})
            continue

        headers = {
            "Authorization": f"Bearer {token}",
            "Content-Type": "application/json",
            "Host": f"127.0.0.1:{port}",
        }
        if mcp_sid and not (isinstance(msg, dict) and msg.get("method") == "initialize"):
            headers["Mcp-Session-Id"] = mcp_sid

        body = json.dumps(msg, ensure_ascii=False).encode("utf-8")
        try:
            r = session.post(f"http://127.0.0.1:{port}/mcp", headers=headers, data=body, timeout=100)
        except requests.RequestException:
            port, token = _ensure_gui_endpoint(app_name, launch_cmd, False)
            if not port or not token:
                if has_id:
                    write_msg({"jsonrpc": "2.0", "id": req_id,
                               "error": {"code": -32000, "message": "Lost connection to Simple Playlist Manager. "
                                         "Check that it is open and AI control is turned on."}})
                continue
            headers["Authorization"] = f"Bearer {token}"
            headers["Host"] = f"127.0.0.1:{port}"
            headers.pop("Mcp-Session-Id", None)
            try:
                r = session.post(f"http://127.0.0.1:{port}/mcp", headers=headers, data=body, timeout=100)
            except requests.RequestException as exc:
                if has_id:
                    write_msg({"jsonrpc": "2.0", "id": req_id, "error": {"code": -32000, "message": str(exc)}})
                continue

        if r.status_code in (401, 404):
            port, token = _ensure_gui_endpoint(app_name, launch_cmd, False)
            mcp_sid = None
            if port and token:
                headers["Authorization"] = f"Bearer {token}"
                headers["Host"] = f"127.0.0.1:{port}"
                headers.pop("Mcp-Session-Id", None)
                try:
                    r = session.post(f"http://127.0.0.1:{port}/mcp", headers=headers, data=body, timeout=100)
                except requests.RequestException:
                    pass

        if r.headers.get("Mcp-Session-Id"):
            mcp_sid = r.headers["Mcp-Session-Id"]
        if r.status_code == 202 or not r.content:
            continue
        try:
            resp = r.json()
        except ValueError:
            if has_id:
                write_msg({"jsonrpc": "2.0", "id": req_id,
                           "error": {"code": -32000, "message": f"HTTP {r.status_code} from app"}})
            continue
        if r.status_code >= 400 and "jsonrpc" not in resp:
            if has_id:
                write_msg({"jsonrpc": "2.0", "id": req_id,
                           "error": {"code": -32000, "message": resp.get("error") or f"HTTP {r.status_code}"}})
            continue
        write_msg(resp)


def _obj_schema(props, required=()):
    return {
        "type": "object",
        "properties": props,
        "required": list(required),
        "additionalProperties": False,
    }


TOOL_SCHEMAS = [
    {
        "name": "get_app_state",
        "description": "Inspect Simple Playlist Manager status, active playlist or library view, selection, filters, playback, and undo stack.",
        "inputSchema": _obj_schema({}),
    },
    {
        "name": "list_playlists",
        "description": "List all playlists in the sidebar (owned, collaborative, followed) plus library views (liked, top, recent).",
        "inputSchema": _obj_schema({
            "filter_query": {"type": "string", "description": "Optional text to type into the sidebar playlist filter."},
            "editable_only": {"type": "boolean", "description": "Only return playlists you can edit."},
        }),
    },
    {
        "name": "open_view",
        "description": "Move the mouse to the left sidebar and open a playlist (by ID, URI, or name) or a library view ('liked', 'top', 'recent').",
        "inputSchema": _obj_schema({
            "target": {"type": "string", "description": "Playlist ID, spotify:playlist URI, playlist name, or one of 'liked', 'top', 'recent'."},
            "top_range": {"type": "string", "enum": ["short_term", "medium_term", "long_term"], "description": "Time range when opening 'top'."},
            "limit": {"type": "integer", "minimum": 1, "maximum": 200, "description": "Max songs to include in response preview."},
        }, required=("target",)),
    },
    {
        "name": "get_songs",
        "description": "Read songs from the open center view or the right-hand Add songs pane.",
        "inputSchema": _obj_schema({
            "origin": {"type": "string", "enum": ["center", "pane"], "description": "Which song list to read (default 'center')."},
            "offset": {"type": "integer", "minimum": 0},
            "limit": {"type": "integer", "minimum": 1, "maximum": 500},
            "query": {"type": "string", "description": "Optional case-insensitive substring filter over title, artist, or album."},
        }),
    },
    {
        "name": "filter_songs",
        "description": "Click the center song filter box or sidebar playlist filter box with the mouse and type a filter query.",
        "inputSchema": _obj_schema({
            "target": {"type": "string", "enum": ["center", "sidebar"], "description": "Filter 'center' songs or 'sidebar' playlists."},
            "query": {"type": "string", "description": "Text to type (empty string clears the filter)."},
        }, required=("query",)),
    },
    {
        "name": "select_songs",
        "description": "Scroll to and select song rows in the center table or Add songs pane with the mouse, optionally switching to Details.",
        "inputSchema": _obj_schema({
            "origin": {"type": "string", "enum": ["center", "pane"]},
            "rows": {"type": "array", "items": {"type": "integer", "minimum": 0}, "description": "0-based song row indices."},
            "uris": {"type": "array", "items": {"type": "string"}, "description": "Spotify track URIs to select."},
            "open_details": {"type": "boolean", "description": "Click the Details tab to inspect full metadata and other playlists containing the song."},
        }),
    },
    {
        "name": "switch_right_tab",
        "description": "Move the mouse to the right panel segmented control and switch between 'add' (Add songs) and 'details' (Details).",
        "inputSchema": _obj_schema({
            "tab": {"type": "string", "enum": ["add", "details"]},
        }, required=("tab",)),
    },
    {
        "name": "search_spotify",
        "description": "Switch to Add songs, click the Spotify search box, type a search query, and return matching Spotify tracks.",
        "inputSchema": _obj_schema({
            "query": {"type": "string", "description": "Spotify track search query."},
            "limit": {"type": "integer", "minimum": 1, "maximum": 50, "description": "Number of results to load (default 20)."},
        }, required=("query",)),
    },
    {
        "name": "open_add_source",
        "description": "In the right-hand Add songs tab, choose a source ('search', 'liked', 'recent', 'top', or a playlist) and optionally filter it.",
        "inputSchema": _obj_schema({
            "source": {"type": "string", "description": "'search', 'liked', 'recent', 'top', or a playlist ID / URI / name."},
            "top_range": {"type": "string", "enum": ["short_term", "medium_term", "long_term"]},
            "filter_query": {"type": "string", "description": "Optional filter text when browsing a non-search source."},
            "limit": {"type": "integer", "minimum": 1, "maximum": 200},
        }, required=("source",)),
    },
    {
        "name": "drag_songs",
        "description": "Visually pick up songs with the Bezier mouse and drag their floating song card into the open playlist or onto a playlist in the left sidebar.",
        "inputSchema": _obj_schema({
            "from_origin": {"type": "string", "enum": ["pane", "center"], "description": "Drag from 'pane' (Add songs) or 'center' (open table)."},
            "rows": {"type": "array", "items": {"type": "integer", "minimum": 0}, "description": "0-based source row indices."},
            "uris": {"type": "array", "items": {"type": "string"}, "description": "Track URIs to drag from the source list."},
            "to_playlist": {"type": "string", "description": "Target playlist ID, URI, or name in the sidebar. Omit to drop into the currently open center playlist."},
            "insert_at": {"type": "integer", "minimum": 0, "description": "0-based row position when dropping into the open center playlist."},
            "move": {"type": "boolean", "description": "Remove dragged songs from their source playlist after dropping onto another playlist."},
            "on_duplicate": {"type": "string", "enum": ["skip", "add"], "description": "How to handle songs already in the destination playlist (default 'skip')."},
        }),
    },
    {
        "name": "reorder_songs",
        "description": "Visually drag selected rows inside the open playlist table to a new row position and save to Spotify.",
        "inputSchema": _obj_schema({
            "rows": {"type": "array", "items": {"type": "integer", "minimum": 0}, "description": "0-based row indices to move."},
            "insert_before": {"type": "integer", "minimum": 0, "description": "0-based row index before which the songs should be dropped (use song count to drop at end)."},
        }, required=("rows", "insert_before")),
    },
    {
        "name": "remove_songs",
        "description": "Select songs in the open playlist (or Liked Songs) and click Remove / Unlike with the mouse.",
        "inputSchema": _obj_schema({
            "rows": {"type": "array", "items": {"type": "integer", "minimum": 0}},
            "uris": {"type": "array", "items": {"type": "string"}},
        }),
    },
    {
        "name": "sort_playlist",
        "description": "Preview or save a playlist sort by Title, Artist, Album, Date added, Length, or Release date (or reset to Custom order).",
        "inputSchema": _obj_schema({
            "field": {"type": "string", "enum": ["Custom order", "Title", "Artist", "Album", "Date added", "Length", "Release date"]},
            "descending": {"type": "boolean"},
            "save": {"type": "boolean", "description": "Click Save order to persist the sorted order to Spotify."},
            "fast_mode": {"type": "boolean", "description": "For large playlists (>100 moves), allow fast replace if prompted."},
        }, required=("field",)),
    },
    {
        "name": "deduplicate_playlist",
        "description": "Click Find duplicates on the open playlist, choose which copy to keep in the dialog, and remove extra copies.",
        "inputSchema": _obj_schema({
            "keep": {"type": "string", "enum": ["oldest", "newest", "first", "last"], "description": "Which copy in each duplicate group to keep (default 'oldest')."},
            "dry_run": {"type": "boolean", "description": "Only inspect duplicate groups without removing them."},
        }),
    },
    {
        "name": "create_playlist",
        "description": "Click the + button, fill out the New playlist dialog with the mouse, and create the playlist on Spotify.",
        "inputSchema": _obj_schema({
            "name": {"type": "string"},
            "description": {"type": "string"},
            "public": {"type": "boolean"},
            "collaborative": {"type": "boolean"},
            "uris": {"type": "array", "items": {"type": "string"}, "description": "Optional initial Spotify track URIs to add."},
        }, required=("name",)),
    },
    {
        "name": "edit_playlist_details",
        "description": "Open Edit details for a playlist you own, update name, description, public, or collaborative settings with the mouse, and save.",
        "inputSchema": _obj_schema({
            "playlist": {"type": "string", "description": "Playlist ID, URI, or name (defaults to open playlist)."},
            "name": {"type": "string"},
            "description": {"type": "string"},
            "public": {"type": "boolean"},
            "collaborative": {"type": "boolean"},
        }),
    },
    {
        "name": "design_playlist_cover",
        "description": "Open the Cover Editor dialog for a playlist you own, click templates, colors, gradients, typography, shapes, or load a photo with the mouse, and upload the cover.",
        "inputSchema": _obj_schema({
            "playlist": {"type": "string", "description": "Playlist ID, URI, or name (defaults to open playlist)."},
            "template": {"type": "integer", "minimum": 1, "maximum": 8, "description": "Template design number 1 to 8."},
            "solid_color": {"type": "string", "description": "Background hex color from palette (or closest palette swatch)."},
            "gradient_index": {"type": "integer", "minimum": 0, "maximum": 7, "description": "Gradient swatch index 0 to 7."},
            "photo_path": {"type": "string", "description": "Optional local image file path (.jpg, .png, .webp, .bmp)."},
            "zoom": {"type": "integer", "minimum": 100, "maximum": 300},
            "darken": {"type": "integer", "minimum": 0, "maximum": 80},
            "pan_x": {"type": "number", "description": "Horizontal pan delta on cover preview (-200 to 200)."},
            "pan_y": {"type": "number", "description": "Vertical pan delta on cover preview (-200 to 200)."},
            "text": {"type": "string", "description": "Cover title text (empty string clears text)."},
            "font_style": {"type": "string", "enum": ["Bold", "Light", "Serif", "Poster", "Handwritten", "Typewriter"]},
            "font_size": {"type": "integer", "minimum": 40, "maximum": 160},
            "text_color": {"type": "string", "description": "Ink hex color from palette."},
            "valign": {"type": "string", "enum": ["top", "middle", "bottom"]},
            "align": {"type": "string", "enum": ["left", "center", "right"]},
            "shape": {"type": "string", "enum": ["None", "Circle", "Ring", "Arch", "Stripes", "Dots", "Waves", "Frame"]},
        }),
    },
    {
        "name": "merge_playlists",
        "description": "Open Merge playlists, type the new playlist name, check the source playlists with the mouse, and merge them.",
        "inputSchema": _obj_schema({
            "name": {"type": "string", "description": "Name of the merged playlist."},
            "playlists": {"type": "array", "items": {"type": "string"}, "minItems": 2, "description": "At least 2 playlist IDs, URIs, or names."},
            "skip_duplicates": {"type": "boolean"},
        }, required=("name", "playlists")),
    },
    {
        "name": "split_playlist",
        "description": "Open Split playlist on a playlist, set songs per playlist, and split into numbered playlists.",
        "inputSchema": _obj_schema({
            "playlist": {"type": "string", "description": "Playlist ID, URI, or name (defaults to open playlist)."},
            "songs_per_playlist": {"type": "integer", "minimum": 1},
        }, required=("songs_per_playlist",)),
    },
    {
        "name": "add_songs_to_multiple_playlists",
        "description": "Open the batch Add to playlists dialog for selected/specified songs, check multiple target playlists with the mouse, and add them.",
        "inputSchema": _obj_schema({
            "from_origin": {"type": "string", "enum": ["center", "pane"]},
            "rows": {"type": "array", "items": {"type": "integer", "minimum": 0}},
            "uris": {"type": "array", "items": {"type": "string"}},
            "targets": {"type": "array", "items": {"type": "string"}, "minItems": 1, "description": "Target playlist IDs, URIs, or names."},
            "skip_existing": {"type": "boolean"},
        }, required=("targets",)),
    },
    {
        "name": "import_songs",
        "description": "Import a list of 'Artist - Title' lines, track URIs, or a CSV file into a new playlist via the Import dialog.",
        "inputSchema": _obj_schema({
            "name": {"type": "string", "description": "Name of the new playlist."},
            "lines": {"type": "array", "items": {"type": "string"}, "description": "Lines formatted as 'Artist - Title' or 'spotify:track:...'."},
            "csv_path": {"type": "string", "description": "Optional path to a local CSV file to import instead of lines."},
            "unmatched_policy": {"type": "string", "enum": ["best_match", "skip"], "description": "How to resolve uncertain matches in the review step (default 'best_match')."},
        }),
    },
    {
        "name": "export_playlist_csv",
        "description": "Export a playlist to a UTF-8 CSV file.",
        "inputSchema": _obj_schema({
            "playlist": {"type": "string", "description": "Playlist ID, URI, or name (defaults to open playlist)."},
            "output_path": {"type": "string", "description": "Destination .csv file path (defaults to Documents/<playlist>.csv)."},
        }),
    },
    {
        "name": "save_library_as_playlist",
        "description": "Open Liked Songs, Top tracks, or Recently played, click Save as playlist, and create a playlist from it.",
        "inputSchema": _obj_schema({
            "library": {"type": "string", "enum": ["liked", "top", "recent"]},
            "name": {"type": "string", "description": "Name for the new playlist."},
            "top_range": {"type": "string", "enum": ["short_term", "medium_term", "long_term"]},
            "newest_limit": {"type": "integer", "minimum": 1, "maximum": 10000, "description": "Optional limit for newest Liked Songs."},
        }, required=("library",)),
    },
    {
        "name": "like_songs",
        "description": "Save or remove songs from Liked Songs (from center table, Add songs pane, currently playing track, or track URIs).",
        "inputSchema": _obj_schema({
            "liked": {"type": "boolean", "description": "True to like, False to unlike."},
            "target": {"type": "string", "enum": ["center", "pane", "playing"]},
            "rows": {"type": "array", "items": {"type": "integer", "minimum": 0}},
            "uris": {"type": "array", "items": {"type": "string"}},
        }, required=("liked",)),
    },
    {
        "name": "delete_playlists",
        "description": "Delete or unfollow one or more playlists (requires 'Allow deleting playlists' to be enabled in AI control settings).",
        "inputSchema": _obj_schema({
            "playlists": {"type": "array", "items": {"type": "string"}, "minItems": 1, "description": "Playlist IDs, URIs, or names."},
        }, required=("playlists",)),
    },
    {
        "name": "undo",
        "description": "Click Undo to revert the most recent playlist or library change.",
        "inputSchema": _obj_schema({}),
    },
    {
        "name": "refresh_library",
        "description": "Refresh playlists, open library view, and playback state from Spotify.",
        "inputSchema": _obj_schema({}),
    },
    {
        "name": "control_playback",
        "description": "Operate the Now Playing bar and playback controls with the mouse (play, pause, skip, seek, volume, mute, shuffle, repeat, queue, devices, transfer).",
        "inputSchema": _obj_schema({
            "action": {
                "type": "string",
                "enum": ["play_open", "play_row", "toggle", "pause", "resume", "next", "previous",
                         "seek", "volume", "mute", "shuffle", "repeat", "queue", "devices", "transfer"],
            },
            "origin": {"type": "string", "enum": ["center", "pane"], "description": "Used with 'play_row' or 'queue'."},
            "row": {"type": "integer", "minimum": 0, "description": "0-based row index for 'play_row'."},
            "rows": {"type": "array", "items": {"type": "integer", "minimum": 0}, "description": "Row indices for 'queue'."},
            "uris": {"type": "array", "items": {"type": "string"}, "description": "Track URIs for 'queue'."},
            "position_ms": {"type": "integer", "minimum": 0, "description": "Seek position in milliseconds for 'seek'."},
            "volume_percent": {"type": "integer", "minimum": 0, "maximum": 100, "description": "Volume 0-100 for 'volume'."},
            "shuffle_on": {"type": "boolean", "description": "Desired shuffle state for 'shuffle'."},
            "repeat_mode": {"type": "string", "enum": ["off", "context", "track"], "description": "Desired repeat mode for 'repeat'."},
            "device": {"type": "string", "description": "Device ID or name for 'transfer'."},
        }, required=("action",)),
    },
]


class McpController(QObject):
    def __init__(self, window, spm):
        super().__init__(window)
        self.window = window
        self.spm = spm
        self.overlay = AiCursorOverlay(window)
        self.choreo = Choreographer(window, self.overlay)
        self._handlers = {
            "get_app_state": ("Inspecting app", self._tool_get_app_state),
            "list_playlists": ("Listing playlists", self._tool_list_playlists),
            "open_view": ("Opening view", self._tool_open_view),
            "get_songs": ("Reading songs", self._tool_get_songs),
            "filter_songs": ("Filtering", self._tool_filter_songs),
            "select_songs": ("Selecting songs", self._tool_select_songs),
            "switch_right_tab": ("Switching tab", self._tool_switch_right_tab),
            "search_spotify": ("Searching Spotify", self._tool_search_spotify),
            "open_add_source": ("Browsing source", self._tool_open_add_source),
            "drag_songs": ("Dragging songs", self._tool_drag_songs),
            "reorder_songs": ("Reordering songs", self._tool_reorder_songs),
            "remove_songs": ("Removing songs", self._tool_remove_songs),
            "sort_playlist": ("Sorting playlist", self._tool_sort_playlist),
            "deduplicate_playlist": ("Finding duplicates", self._tool_deduplicate_playlist),
            "create_playlist": ("Creating playlist", self._tool_create_playlist),
            "edit_playlist_details": ("Editing details", self._tool_edit_playlist_details),
            "design_playlist_cover": ("Designing cover", self._tool_design_playlist_cover),
            "merge_playlists": ("Merging playlists", self._tool_merge_playlists),
            "split_playlist": ("Splitting playlist", self._tool_split_playlist),
            "add_songs_to_multiple_playlists": ("Adding to playlists", self._tool_add_to_many),
            "import_songs": ("Importing songs", self._tool_import_songs),
            "export_playlist_csv": ("Exporting CSV", self._tool_export_csv),
            "save_library_as_playlist": ("Saving as playlist", self._tool_save_library),
            "like_songs": ("Updating Liked Songs", self._tool_like_songs),
            "delete_playlists": ("Deleting playlist", self._tool_delete_playlists),
            "undo": ("Undoing", self._tool_undo),
            "refresh_library": ("Refreshing", self._tool_refresh_library),
            "control_playback": ("Controlling playback", self._tool_control_playback),
        }

    def tool_schemas(self):
        return TOOL_SCHEMAS

    def has_tool(self, name):
        return name in self._handlers

    def invoke_tool(self, name, args):
        label, fn = self._handlers[name]
        return self.choreo.submit_sync(label, lambda c: fn(c, args))

    def resource_schemas(self):
        return [
            {"uri": "spm://state", "name": "Application State",
             "description": "Current view, selection, filters, playback, and undo state.", "mimeType": "application/json"},
            {"uri": "spm://playlists", "name": "Playlists and Library",
             "description": "All playlists and library views loaded in Simple Playlist Manager.", "mimeType": "application/json"},
            {"uri": "spm://playback", "name": "Playback State",
             "description": "Current Spotify playback state in the Now Playing bar.", "mimeType": "application/json"},
        ]

    def read_resource(self, uri):
        if uri == "spm://state":
            return self.choreo.submit_sync("Reading state", lambda c: self._tool_get_app_state(c, {}))
        if uri == "spm://playlists":
            return self.choreo.submit_sync("Reading playlists", lambda c: self._tool_list_playlists(c, {}))
        if uri == "spm://playback":
            return self.choreo.submit_sync("Reading playback", lambda c: self._read_playback_gen(c))
        raise KeyError(uri)

    def prompt_schemas(self):
        return [
            {
                "name": "curate_playlist",
                "description": "Search Spotify and build or expand a themed playlist visually with drag and drop.",
                "arguments": [
                    {"name": "theme", "description": "Mood, genre, or theme for the playlist.", "required": True},
                    {"name": "playlist_name", "description": "Target playlist name to create or open.", "required": False},
                ],
            },
            {
                "name": "clean_up_playlist",
                "description": "Open a playlist, remove duplicates, and sort it cleanly.",
                "arguments": [
                    {"name": "playlist", "description": "Playlist name or ID.", "required": True},
                ],
            },
        ]

    def get_prompt(self, name, args):
        if name == "curate_playlist":
            theme = args.get("theme") or "chill late night music"
            pname = args.get("playlist_name") or ""
            target_hint = f" named '{pname}'" if pname else ""
            return {
                "description": "Curate a playlist visually in Simple Playlist Manager",
                "messages": [{
                    "role": "user",
                    "content": {
                        "type": "text",
                        "text": (
                            f"Use Simple Playlist Manager's MCP tools to create or open a playlist{target_hint} for '{theme}', "
                            f"search Spotify for fitting tracks with search_spotify, drag the best matches into the playlist "
                            f"with drag_songs, and design a matching cover with design_playlist_cover."
                        ),
                    },
                }],
            }
        if name == "clean_up_playlist":
            pl = args.get("playlist") or ""
            return {
                "description": "Clean duplicates and sort a playlist",
                "messages": [{
                    "role": "user",
                    "content": {
                        "type": "text",
                        "text": (
                            f"Open playlist '{pl}' with open_view, inspect its tracks, remove duplicate songs with "
                            f"deduplicate_playlist, and sort it cleanly with sort_playlist."
                        ),
                    },
                }],
            }
        return None

    def preview_mouse(self):
        w = self.window

        def gen(c):
            rect = w.rect()
            p_a = clamp_point(QPointF(rect.width() * 0.28, rect.height() * 0.34), rect, 40.0)
            p_b = clamp_point(QPointF(rect.width() * 0.68, rect.height() * 0.56), rect, 40.0)
            p_c = clamp_point(QPointF(rect.width() * 0.50, rect.height() * 0.28), rect, 40.0)
            yield ("move", p_a, 0.42, "Hello!")
            yield ("press", False)
            yield ("move", p_b, 0.48, "Bezier curves")
            yield ("press", False)
            yield ("move", p_c, 0.42, "Ready for AI")
            now = time.monotonic()
            self.overlay.wave_start = now
            self.overlay.wave_until = now + 0.45
            yield ("pause", 0.5)
            return {"ok": True}

        self.choreo.run_local("Hello!", gen)

    def _require_connected(self):
        w = self.window
        if w.stack.currentWidget() is w.connect_page or not w.api.connected():
            raise ToolError("Spotify is not connected yet. Connect your Spotify account in the app first.")

    def _require_online(self):
        self._require_connected()
        if self.window.offline:
            raise ToolError("Simple Playlist Manager is offline right now.")

    def _serialize_playlist(self, p):
        sm = self.window.sidebar_model
        return {
            "id": p["id"],
            "uri": f"spotify:playlist:{p['id']}",
            "name": p["name"],
            "description": p["description"],
            "public": bool(p["public"]),
            "collaborative": bool(p["collaborative"]),
            "owner_id": p["owner_id"],
            "owner_name": p["owner_name"],
            "total": p["total"],
            "editable": sm.editable(p),
            "owned": sm.owned(p),
        }

    def _serialize_song(self, song, row=None, in_open=None):
        if not song:
            return {"row": row, "loaded": False}
        spm = self.spm
        data = {
            "row": row,
            "uri": song["uri"],
            "name": song["name"],
            "artists": list(song["artists"]),
            "album": song["album"],
            "duration_ms": song["duration_ms"],
            "duration": spm.format_length(song["duration_ms"]),
            "release_date": song["release_date"],
            "added_at": song["added_at"],
            "explicit": bool(song.get("explicit")),
            "isrc": song.get("isrc") or "",
            "addable": spm.addable(song),
        }
        if in_open is not None:
            data["in_open_playlist"] = bool(in_open)
        return data

    def _playback_snapshot(self):
        w = self.window
        state = w.playback
        if not state or not state.get("item"):
            return {"active": False, "playing": False}
        item = state["item"]
        device = state.get("device") or {}
        return {
            "active": True,
            "playing": bool(state.get("is_playing")),
            "uri": item.get("uri") or "",
            "title": item.get("name") or "",
            "artists": [a["name"] for a in item.get("artists") or [] if a and a.get("name")],
            "progress_ms": w.track_progress(),
            "duration_ms": w.track_length(),
            "shuffle": bool(state.get("shuffle_state")),
            "repeat": state.get("repeat_state") or "off",
            "device_id": device.get("id") or "",
            "device_name": device.get("name") or "",
            "volume_percent": device.get("volume_percent"),
        }

    def _state_snapshot(self):
        w = self.window
        spm = self.spm
        connected = w.stack.currentWidget() is w.main and w.api.connected()
        open_view = None
        if connected:
            if w.source:
                open_view = {"kind": "playlist", **self._serialize_playlist(w.source),
                             "loaded_songs": sum(1 for s in w.song_model.songs if s is not None),
                             "complete": w.feed.complete}
            elif w.library:
                open_view = {"kind": "library", "key": w.library, "name": spm.LIBRARY_NAMES.get(w.library, w.library),
                             "top_range": spm.TOP_RANGES[w.page.range.currentIndex()][0] if w.library == spm.TOP else None,
                             "total": w.song_model.rowCount(), "complete": w.feed.complete}
        pane_kind, pane_val = w.pane_key or w.pane.current_key()
        return {
            "connected": connected,
            "offline": bool(w.offline),
            "playlists_ready": bool(w.playlists_ready),
            "pending_writes": w.pending_writes,
            "user": {"id": w.user_id, "display_name": w.store.get("display_name") or ""},
            "open_view": open_view,
            "center_filter": w.page.filter.text(),
            "sidebar_filter": w.sidebar.filter.text(),
            "sort_preview": {
                "active": w.sort_order is not None,
                "field": w.page.sort.currentText(),
                "descending": bool(w.page.descending),
            },
            "selected_center_rows": w.page.table.selected_rows() if connected else [],
            "selected_pane_rows": w.pane.selected_rows() if connected else [],
            "right_panel": {
                "tab": w.right.tab,
                "add_source": {"kind": pane_kind, "value": pane_val, "query": w.pane.box.text(),
                               "count": w.pane_model.rowCount()},
            },
            "playback": self._playback_snapshot(),
            "undo_available": bool(w.undo_stack),
            "undo_top": w.undo_stack[-1][0] if w.undo_stack else "",
            "last_notice": w.last_notice,
            "permissions": {"allow_delete_playlists": bool(w.store.get("mcp_allow_delete", False))},
        }

    def _find_playlist(self, ref, editable_required=False, owned_required=False):
        w = self.window
        if not ref:
            if w.source:
                playlist = w.source
            else:
                raise ToolError("No playlist specified and no playlist is currently open.")
        else:
            raw = str(ref).strip()
            if raw.startswith("spotify:playlist:"):
                raw = raw.split(":")[-1]
            if "open.spotify.com/playlist/" in raw:
                raw = raw.split("open.spotify.com/playlist/")[-1].split("?")[0].split("/")[0]
            playlists = [p for p in w.sidebar_model.playlists if p]
            playlist = next((p for p in playlists if p["id"] == raw), None)
            if playlist is None:
                low = raw.casefold()
                exact = [p for p in playlists if p["name"].casefold() == low]
                if len(exact) == 1:
                    playlist = exact[0]
                elif len(exact) > 1:
                    editable_exact = [p for p in exact if w.sidebar_model.editable(p)]
                    playlist = editable_exact[0] if len(editable_exact) == 1 else exact[0]
                else:
                    partial = [p for p in playlists if low in p["name"].casefold()]
                    if len(partial) == 1:
                        playlist = partial[0]
                    elif len(partial) > 1:
                        names = ", ".join(f"{p['name']} ({p['id']})" for p in partial[:6])
                        raise ToolError(f"Multiple playlists match '{ref}': {names}. Specify the playlist ID.")
            if playlist is None:
                raise ToolError(f"Playlist not found: {ref}")
        if owned_required and not w.sidebar_model.owned(playlist):
            raise ToolError(f"You do not own '{playlist['name']}', so Spotify does not allow changing that.")
        if editable_required and not w.sidebar_model.editable(playlist):
            raise ToolError(f"'{playlist['name']}' is view-only.")
        return playlist

    def _resolve_rows(self, model, rows=None, uris=None, fallback_selected=None):
        total = model.rowCount()
        if rows is not None:
            picked = [int(r) for r in rows]
            bad = [r for r in picked if r < 0 or r >= total]
            if bad:
                raise ToolError(f"Row index out of range (0..{max(0, total - 1)}): {bad}")
            return sorted(dict.fromkeys(picked))
        if uris:
            wanted = {str(u).strip() for u in uris if str(u).strip()}
            matched = [i for i, s in enumerate(model.songs) if s and s["uri"] in wanted]
            if not matched:
                raise ToolError("None of the specified track URIs were found in the target list.")
            return matched
        if fallback_selected is not None:
            sel = fallback_selected()
            if sel:
                return sel
        raise ToolError("Specify 'rows' or 'uris', or select songs first.")

    def _drag_pixmap(self, songs):
        w = self.window
        spm = self.spm
        images = (songs[0].get("images") or []) if songs else []
        cover = (w.art.pixmap(images, spm.SOURCE_THUMB, 4)
                 or w.art.pixmap(images, spm.THUMB, 4)
                 or w.art.empty(spm.SOURCE_THUMB, 4))
        return spm.drag_card(songs, cover, w.devicePixelRatioF())

    def _open_dialog_box(self, c, dialog):
        closed = {"done": False}
        dialog.show()
        self.overlay.raise_()

        def cleanup():
            if not closed["done"]:
                closed["done"] = True
                try:
                    dialog.hide()
                    dialog.deleteLater()
                except RuntimeError:
                    pass

        c.add_cleanup(cleanup)
        return cleanup

    def _read_playback_gen(self, c):
        w = self.window
        if w.stack.currentWidget() is w.main:
            yield ("move", c.widget_point(w.player.play), None, "Checking playback")
        return self._playback_snapshot()

    def _tool_get_app_state(self, c, args):
        w = self.window
        target = w.page.name if w.stack.currentWidget() is w.main and w.page.name.isVisible() else w
        yield ("move", c.widget_point(target), None, "Inspecting app")
        yield ("pause", 0.08)
        return self._state_snapshot()

    def _tool_list_playlists(self, c, args):
        self._require_connected()
        w = self.window
        spm = self.spm
        if not w.playlists_ready and not w.offline:
            yield ("wait_until", lambda: w.playlists_ready or w.offline, 25.0)
        if "filter_query" in args and args["filter_query"] is not None:
            q = str(args["filter_query"])
            yield ("move", c.widget_point(w.sidebar.filter), None, "Filtering playlists")
            yield ("press", False)
            yield ("type", w.sidebar.filter, q, True)
        else:
            yield ("move", c.widget_point(w.sidebar.view.viewport(), QPointF(90, 48)), None, "Reading playlists")
        editable_only = bool(args.get("editable_only", False))
        items = []
        for p in w.sidebar_model.playlists:
            if not p:
                continue
            if editable_only and not w.sidebar_model.editable(p):
                continue
            if w.sidebar_model.query and w.sidebar_model.query not in p["name"].casefold():
                continue
            items.append(self._serialize_playlist(p))
        libraries = [
            {"key": spm.LIKED, "name": spm.LIBRARY_NAMES[spm.LIKED], "total": w.sidebar_model.liked_total},
            {"key": spm.TOP, "name": spm.LIBRARY_NAMES[spm.TOP], "ranges": [k for k, _ in spm.TOP_RANGES]},
            {"key": spm.RECENT, "name": spm.LIBRARY_NAMES[spm.RECENT]},
        ]
        return {"count": len(items), "playlists": items, "library_views": libraries}

    def _sidebar_click_key(self, c, key, badge="Opening"):
        w = self.window
        row = w.sidebar_model.row_of(key)
        if row < 0 and w.sidebar.filter.text():
            yield ("move", c.widget_point(w.sidebar.filter), None, "Clearing filter")
            yield ("press", False)
            yield ("type", w.sidebar.filter, "", True)
            row = w.sidebar_model.row_of(key)
        if row < 0:
            raise ToolError("Target item is not visible in the sidebar.")
        idx = w.sidebar_model.index(row, 0)
        vp_center = c.widget_point(w.sidebar.view.viewport())
        rect = w.sidebar.view.visualRect(idx)
        if not (rect.isValid() and w.sidebar.view.viewport().rect().adjusted(0, 8, 0, -8).contains(rect.center())):
            yield ("move", vp_center, None, "Scrolling playlists")
        pt = yield ("scroll_view", w.sidebar.view, idx)
        yield ("move", pt, None, badge)
        yield ("press", False)
        w.open_timer.stop()
        kind, val = key
        if kind == "playlist":
            pl = w.sidebar_model.find(val)
            w.open_source("playlist", pl)
        else:
            w.open_source("library", val)

    def _tool_open_view(self, c, args):
        self._require_connected()
        w = self.window
        spm = self.spm
        if not w.playlists_ready and not w.offline:
            yield ("wait_until", lambda: w.playlists_ready or w.offline, 25.0)
        target = str(args["target"]).strip()
        low = target.casefold()
        lib_alias = {
            "liked": spm.LIKED, "liked songs": spm.LIKED,
            "top": spm.TOP, "top tracks": spm.TOP,
            "recent": spm.RECENT, "recently played": spm.RECENT,
        }
        if low in lib_alias:
            lkey = lib_alias[low]
            yield from self._sidebar_click_key(c, ("library", lkey), f"Opening {spm.LIBRARY_NAMES[lkey]}")
            if lkey == spm.TOP and args.get("top_range"):
                wanted = args["top_range"]
                r_idx = next((i for i, (k, _) in enumerate(spm.TOP_RANGES) if k == wanted), None)
                if r_idx is not None and w.page.range.currentIndex() != r_idx:
                    yield ("wait_until", lambda: w.feed.complete or w.offline, 20.0)
                    yield ("move", c.widget_point(w.page.range), None, "Changing range")
                    yield ("press", False)
                    w.page.range.setCurrentIndex(r_idx)
        else:
            playlist = self._find_playlist(target)
            yield from self._sidebar_click_key(c, ("playlist", playlist["id"]), f"Opening {playlist['name']}")
            if not w.sidebar_model.editable(playlist):
                return {"view": self._serialize_playlist(playlist), "view_only": True, "songs": []}

        yield ("wait_until", lambda: w.feed.complete or w.offline, 30.0)
        limit = int(args.get("limit") or 50)
        songs = [self._serialize_song(s, i) for i, s in enumerate(w.song_model.songs[:limit]) if s]
        return {
            "view": self._state_snapshot()["open_view"],
            "total_songs": w.song_model.rowCount(),
            "returned_songs": len(songs),
            "songs": songs,
        }

    def _tool_get_songs(self, c, args):
        self._require_connected()
        w = self.window
        origin = args.get("origin") or "center"
        offset = int(args.get("offset") or 0)
        limit = int(args.get("limit") or 100)
        query = (args.get("query") or "").strip().casefold()
        if origin == "center":
            yield ("move", c.widget_point(w.page.table.viewport(), QPointF(160, 44)), None, "Reading songs")
            if w.source_key and not w.feed.complete and not w.offline:
                if not (w.source and not w.sidebar_model.editable(w.source)):
                    yield ("wait_until", lambda: w.feed.complete or w.offline, 25.0)
            raw_songs = w.song_model.songs
            in_set = None
        else:
            if w.right.tab != "add":
                yield from self._switch_tab_gen(c, "add")
            yield ("move", c.widget_point(w.pane.view.viewport(), QPointF(100, 44)), None, "Reading Add songs")
            if w.pane_key and w.pane_key[0] != "search" and not w.pane_feed.complete and not w.offline:
                yield ("wait_until", lambda: w.pane_feed.complete or w.offline, 25.0)
            raw_songs = w.pane_model.songs
            in_set = w.pane_model.in_playlist

        matched = []
        for idx, s in enumerate(raw_songs):
            if not s:
                continue
            if query:
                hay = f"{s['name']} {' '.join(s['artists'])} {s['album']}".casefold()
                if query not in hay:
                    continue
            matched.append(self._serialize_song(s, idx, (s["uri"] in in_set) if in_set is not None else None))
        sliced = matched[offset:offset + limit]
        return {"origin": origin, "total_matching": len(matched), "offset": offset, "songs": sliced}

    def _tool_filter_songs(self, c, args):
        self._require_connected()
        w = self.window
        target = args.get("target") or "center"
        query = str(args.get("query") or "")
        box = w.sidebar.filter if target == "sidebar" else w.page.filter
        if not box.isVisible():
            raise ToolError("That filter box is not visible in the current view.")
        yield ("move", c.widget_point(box), None, "Filtering")
        yield ("press", False)
        yield ("type", box, query, True)
        if target == "sidebar":
            visible = [self._serialize_playlist(val) for kind, val in w.sidebar_model.rows if kind == "playlist"]
            return {"target": "sidebar", "query": query, "visible_count": len(visible), "playlists": visible[:50]}
        rows = [w.proxy.mapToSource(w.proxy.index(i, 0)).row() for i in range(w.proxy.rowCount())]
        preview = [self._serialize_song(w.song_model.songs[r], r) for r in rows[:50] if w.song_model.songs[r]]
        return {"target": "center", "query": query, "visible_count": len(rows), "songs": preview}

    def _switch_tab_gen(self, c, tab):
        w = self.window
        item = w.right.tabs.items.get(tab)
        target_widget = item if item is not None else w.right.tabs
        yield ("move", c.widget_point(target_widget), None, "Details" if tab == "details" else "Add songs")
        yield ("press", False)
        w.right.set_tab(tab)
        yield ("pause", 0.08)

    def _tool_switch_right_tab(self, c, args):
        self._require_connected()
        tab = args["tab"]
        yield from self._switch_tab_gen(c, tab)
        return {"tab": self.window.right.tab}

    def _select_in_view_gen(self, c, origin, source_rows, badge="Selecting songs"):
        w = self.window
        from PySide6.QtCore import QItemSelection, QItemSelectionModel
        if origin == "center":
            view, proxy, model = w.page.table, w.proxy, w.song_model
            if w.page.body.currentWidget() is not view:
                raise ToolError("The center song table is not active.")
        else:
            if w.right.tab != "add":
                yield from self._switch_tab_gen(c, "add")
            view, proxy, model = w.pane.view, w.pane_proxy, w.pane_model

        proxy_indices = []
        for r in source_rows:
            src_idx = model.index(r, 0)
            p_idx = proxy.mapFromSource(src_idx)
            if p_idx.isValid():
                proxy_indices.append(p_idx)
        if not proxy_indices and origin == "center" and w.page.filter.text():
            yield ("move", c.widget_point(w.page.filter), None, "Clearing filter")
            yield ("press", False)
            yield ("type", w.page.filter, "", True)
            for r in source_rows:
                p_idx = proxy.mapFromSource(model.index(r, 0))
                if p_idx.isValid():
                    proxy_indices.append(p_idx)
        if not proxy_indices:
            raise ToolError("Target songs are filtered out or unavailable.")

        first = proxy_indices[0]
        rect = view.visualRect(first)
        if not (rect.isValid() and view.viewport().rect().adjusted(0, 10, 0, -10).contains(rect.center())):
            yield ("move", c.widget_point(view.viewport()), None, "Scrolling")
        pt = yield ("scroll_view", view, first)
        yield ("move", pt, None, badge)
        yield ("press", False)

        sel = QItemSelection()
        cols = max(1, proxy.columnCount())
        for p_idx in proxy_indices:
            sel.select(proxy.index(p_idx.row(), 0), proxy.index(p_idx.row(), cols - 1))
        view.selectionModel().select(sel, QItemSelectionModel.SelectionFlag.ClearAndSelect)
        view.setCurrentIndex(first)
        w.selection_changed(origin)
        return pt

    def _tool_select_songs(self, c, args):
        self._require_connected()
        w = self.window
        origin = args.get("origin") or "center"
        model = w.song_model if origin == "center" else w.pane_model
        if not args.get("rows") and not args.get("uris"):
            view = w.page.table if origin == "center" else w.pane.view
            view.clearSelection()
            w.selection_changed(origin)
            return {"selected": []}
        rows = self._resolve_rows(model, args.get("rows"), args.get("uris"))
        yield from self._select_in_view_gen(c, origin, rows)
        if args.get("open_details"):
            yield from self._switch_tab_gen(c, "details")
            if len(rows) == 1:
                song = model.songs[rows[0]]
                aid = (song or {}).get("album_id")
                if aid and w.labels.get(aid) is None:
                    yield ("wait_until", lambda: w.labels.get(aid) is not None, 4.0)
        selected_songs = []
        for r in rows:
            s = model.songs[r]
            if not s:
                continue
            entry = self._serialize_song(s, r)
            entry["track_number"] = s.get("track_number") or 0
            entry["disc_number"] = s.get("disc_number") or 0
            entry["album_type"] = s.get("album_type") or ""
            entry["label"] = w.labels.get(s.get("album_id")) or ""
            exclude = w.source["id"] if (origin == "center" and w.source) else None
            entry["also_in_playlists"] = [{"id": pid, "name": pname} for pid, pname in w.places_for(s["uri"], exclude)]
            selected_songs.append(entry)
        return {"origin": origin, "selected_rows": rows, "songs": selected_songs}

    def _tool_search_spotify(self, c, args):
        self._require_online()
        w = self.window
        spm = self.spm
        query = str(args["query"]).strip()
        if not query:
            raise ToolError("Search query cannot be empty.")
        limit = clamp(int(args.get("limit") or 20), 1, 50)
        if w.right.tab != "add":
            yield from self._switch_tab_gen(c, "add")
        if w.pane.current_key() != ("search", ""):
            yield ("move", c.widget_point(w.pane.picker), None, "Choosing Search Spotify")
            yield ("press", False)
            w.pane.select_key(("search", ""))
        yield ("move", c.widget_point(w.pane.box), None, f"Searching '{query}'")
        yield ("press", False)
        w.pane.query = ""
        yield ("type", w.pane.box, query, True)
        w.pane.start()
        for extra in range(spm.SEARCH_PAGE, limit, spm.SEARCH_PAGE):
            w.pane.fetch(extra)

        def loaded():
            songs = w.pane_model.songs
            total = w.pane_model.total
            if total == 0:
                return True
            target_n = min(limit, total) if total is not None else min(limit, spm.SEARCH_PAGE)
            return target_n > 0 and len(songs) >= target_n and all(s is not None for s in songs[:target_n])

        yield ("wait_until", loaded, 20.0)
        in_set = w.pane_model.in_playlist
        results = [self._serialize_song(s, i, s["uri"] in in_set)
                   for i, s in enumerate(w.pane_model.songs[:limit]) if s]
        return {"query": query, "total_available": w.pane_model.total or len(results), "results": results}

    def _tool_open_add_source(self, c, args):
        self._require_connected()
        w = self.window
        spm = self.spm
        if w.right.tab != "add":
            yield from self._switch_tab_gen(c, "add")
        raw = str(args["source"]).strip()
        low = raw.casefold()
        if low in ("search", "search spotify"):
            key = ("search", "")
        elif low in ("liked", "liked songs"):
            key = ("library", spm.LIKED)
        elif low in ("recent", "recently played"):
            key = ("library", spm.RECENT)
        elif low in ("top", "top tracks"):
            tr = args.get("top_range") or w.store.get("top_range", "short_term")
            key = ("top", tr)
        else:
            pl = self._find_playlist(raw, editable_required=True)
            key = ("playlist", pl["id"])

        w.refresh_picker()
        yield ("move", c.widget_point(w.pane.picker), None, "Selecting source")
        yield ("press", False)
        w.pane.select_key(key)
        if key[0] != "search":
            yield ("wait_until", lambda: w.pane_feed.complete or w.offline, 25.0)
            if "filter_query" in args and args["filter_query"] is not None:
                fq = str(args["filter_query"])
                yield ("move", c.widget_point(w.pane.box), None, "Filtering source")
                yield ("press", False)
                yield ("type", w.pane.box, fq, True)
        limit = int(args.get("limit") or 50)
        in_set = w.pane_model.in_playlist
        rows = [w.pane_proxy.mapToSource(w.pane_proxy.index(i, 0)).row()
                for i in range(min(limit, w.pane_proxy.rowCount()))]
        songs = [self._serialize_song(w.pane_model.songs[r], r, w.pane_model.songs[r]["uri"] in in_set)
                 for r in rows if w.pane_model.songs[r]]
        return {"source": {"kind": key[0], "value": key[1]}, "count": w.pane_proxy.rowCount(), "songs": songs}

    def _commit_add_songs_gen(self, c, playlist, songs, position=None, move=None, on_duplicate="skip"):
        w = self.window
        spm = self.spm
        songs = [s for s in songs if spm.addable(s)]
        if not songs:
            raise ToolError("None of the selected songs can be added through Spotify's API.")
        pid = playlist["id"]
        is_open = bool(w.source) and w.source["id"] == pid
        if is_open and not w.feed.complete:
            yield ("wait_until", lambda: w.feed.complete or w.offline, 25.0)
        if move and move[0] == pid:
            raise ToolError("Source and destination playlists are the same.")

        existing = None
        if is_open:
            existing = list(w.song_model.uris())
        else:
            known = w.members.get(pid)
            if known and known[0] == playlist["snapshot_id"]:
                existing = list(known[1])
            else:
                box = {"uris": None, "err": None, "done": False}
                w.jobs.submit(
                    lambda: w.api.all_uris(pid),
                    lambda uris: box.update(uris=uris, done=True),
                    lambda err: box.update(err=err, done=True),
                    priority=0,
                )
                yield ("wait_until", lambda: box["done"], 25.0)
                if box["err"] is not None:
                    raise box["err"]
                existing = box["uris"] or []

        chosen = songs
        present = {s["uri"] for s in songs} & set(existing)
        if present:
            many = len(songs) > 1
            text = (f"{len(present)} of these songs {'is' if len(present) == 1 else 'are'} already in "
                    f"{playlist['name']}." if many else f"This song is already in {playlist['name']}.")
            buttons = ["Skip them", "Add anyway"] if many else ["Add anyway"]
            if not many and on_duplicate == "skip":
                w.notify("Nothing to add. That song is already there.", info=True)
                return {"added": 0, "skipped_duplicates": 1, "playlist": self._serialize_playlist(playlist)}
            dlg = spm.Dialog("Already in the playlist", w, buttons[0])
            dlg.text(text)
            extra_btn = None
            if len(buttons) > 1:
                extra_btn = PushButton(buttons[1])
                dlg.buttonLayout.insertWidget(1, extra_btn, 1, Qt.AlignmentFlag.AlignVCenter)
            cleanup = self._open_dialog_box(c, dlg)
            yield ("pause", 0.22)
            pick_add = on_duplicate == "add"
            target_btn = (extra_btn if (many and pick_add) else dlg.yesButton)
            yield ("move", c.widget_point(target_btn), None, "Add anyway" if pick_add else "Skipping duplicates")
            yield ("press", False)
            yield ("pause", 0.08)
            cleanup()
            if many and not pick_add:
                chosen = [s for s in songs if s["uri"] not in present]

        uris = [s["uri"] for s in chosen]
        if not uris and move is None:
            w.notify("Nothing to add. Those songs are already there.", info=True)
            return {"added": 0, "skipped_duplicates": len(present), "playlist": self._serialize_playlist(playlist)}

        current = w.song_model.uris() if is_open else None
        if is_open and uris:
            at = len(current) if position is None else clamp(int(position), 0, len(current))
            position = at
            stamp = spm.now_stamp()
            w.cancel_preview()
            w.song_model.insert(at, [dict(s, added_at=stamp, added_by=w.user_id) for s in chosen])
            w.pane_model.set_in_playlist(w.song_model.uris())
            w.update_header()
        if move:
            w.take_rows(move)

        def run():
            undo_add = w.editor.add(pid, uris, current, position) if uris else None
            if not move:
                return undo_add
            undo_remove = w.editor.remove_rows(move[0], move[1], move[2])
            return lambda: (undo_remove(), undo_add and undo_add())

        count = len(move[1]) if move else len(uris)
        w.write(f"{'Moved' if move else 'Added'} {spm.plural(count, 'song')} to {playlist['name']}.", run,
                [pid] + ([move[0]] if move else []), keep_pane=move[0] if move and move[3] == "pane" else None)
        yield ("wait_until", lambda: w.pending_writes == 0, 35.0)
        refreshed = w.sidebar_model.find(pid) or playlist
        return {
            "action": "moved" if move else "added",
            "added": len(uris),
            "skipped_duplicates": len(songs) - len(chosen),
            "playlist": self._serialize_playlist(refreshed),
        }

    def _table_drop_target(self, c, insert_at):
        w = self.window
        table = w.page.table
        if w.page.body.currentWidget() is not table or w.proxy.rowCount() == 0:
            vp = w.page.body
            tl = vp.mapTo(w, QPoint(16, 28))
            tr = vp.mapTo(w, QPoint(max(32, vp.width() - 16), 28))
            center = c.widget_point(vp)
            return center, (float(tl.x()), float(tr.x()), float(tl.y()))
        p_count = w.proxy.rowCount()
        at = p_count if insert_at is None else clamp(int(insert_at), 0, p_count)
        vis_row = min(at, p_count - 1)
        p_idx = w.proxy.index(vis_row, 1)
        table.scrollTo(p_idx, QAbstractItemView.ScrollHint.EnsureVisible)
        r = table.visualRect(p_idx)
        y_local = r.top() if at < p_count else r.bottom()
        vp = table.viewport()
        y_local = clamp(y_local, 4, max(6, vp.height() - 4))
        left_pt = vp.mapTo(w, QPoint(10, int(y_local)))
        right_pt = vp.mapTo(w, QPoint(max(20, vp.width() - 10), int(y_local)))
        drop_pt = QPointF((left_pt.x() + right_pt.x()) * 0.46, float(left_pt.y()))
        return clamp_point(drop_pt, w.rect(), 10.0), (float(left_pt.x()), float(right_pt.x()), float(left_pt.y()))

    def _tool_drag_songs(self, c, args):
        self._require_online()
        w = self.window
        spm = self.spm
        origin = args.get("from_origin") or "pane"
        model = w.pane_model if origin == "pane" else w.song_model
        fallback = w.pane.selected_rows if origin == "pane" else w.page.table.selected_rows
        rows = self._resolve_rows(model, args.get("rows"), args.get("uris"), fallback)
        songs = [model.songs[r] for r in rows if model.songs[r] and spm.addable(model.songs[r])]
        if not songs:
            raise ToolError("No addable songs found at the requested rows.")

        to_ref = args.get("to_playlist")
        want_move = bool(args.get("move", False))
        on_dup = args.get("on_duplicate") or "skip"

        if to_ref:
            target_pl = self._find_playlist(to_ref, editable_required=True)
            s_row = w.sidebar_model.row_of(("playlist", target_pl["id"]))
            if s_row < 0 and w.sidebar.filter.text():
                yield ("move", c.widget_point(w.sidebar.filter), None, "Clearing playlist filter")
                yield ("press", False)
                yield ("type", w.sidebar.filter, "", True)
                s_row = w.sidebar_model.row_of(("playlist", target_pl["id"]))
            if s_row < 0:
                raise ToolError(f"Playlist '{target_pl['name']}' is not visible in the sidebar.")
            s_idx = w.sidebar_model.index(s_row, 0)
            s_rect = w.sidebar.view.visualRect(s_idx)
            if not (s_rect.isValid() and w.sidebar.view.viewport().rect().adjusted(0, 8, 0, -8).contains(s_rect.center())):
                yield ("move", c.widget_point(w.sidebar.view.viewport()), None, "Scrolling sidebar")
                yield ("scroll_view", w.sidebar.view, s_idx)
            start_pt = yield from self._select_in_view_gen(c, origin, rows, f"Grabbing {spm.plural(len(songs), 'song')}")
            end_pt = c.view_index_point(w.sidebar.view, s_idx, 0.45)
            pixmap = self._drag_pixmap(songs)
            c.add_cleanup(lambda: w.sidebar.view._setHoverRow(-1))

            def on_move(pt, _u):
                vp = w.sidebar.view.viewport()
                local = vp.mapFrom(w, QPoint(round(pt.x()), round(pt.y())))
                if vp.rect().contains(local):
                    idx = w.sidebar.view.indexAt(local)
                    w.sidebar.view._setHoverRow(idx.row() if idx.isValid() else -1)
                else:
                    w.sidebar.view._setHoverRow(-1)

            self.overlay.badge = f"Dropping on {target_pl['name']}"
            yield ("drag", start_pt, end_pt, pixmap, on_move, lambda: w.sidebar.view._setHoverRow(-1))
            move_info = w.move_info(origin, rows) if want_move else None
            res = yield from self._commit_add_songs_gen(c, target_pl, songs, None, move_info, on_dup)
            return res

        if origin == "center":
            raise ToolError("To reorder songs within the open playlist, use reorder_songs or specify 'to_playlist'.")
        if not w.editable_source():
            raise ToolError("Open an editable playlist first, or pass 'to_playlist' to drop onto a sidebar playlist.")
        if not w.feed.complete:
            yield ("wait_until", lambda: w.feed.complete or w.offline, 25.0)
        if w.sort_order is not None or w.proxy.query:
            w.reset_tools()

        start_pt = yield from self._select_in_view_gen(c, "pane", rows, f"Grabbing {spm.plural(len(songs), 'song')}")
        insert_at = args.get("insert_at")
        end_pt, drop_line = self._table_drop_target(c, insert_at)
        pixmap = self._drag_pixmap(songs)

        def on_move(_pt, u):
            self.overlay.drop_line = drop_line if u >= 0.30 else None

        self.overlay.badge = f"Adding to {w.source['name']}"
        yield ("drag", start_pt, end_pt, pixmap, on_move, None)
        res = yield from self._commit_add_songs_gen(c, w.source, songs, insert_at, None, on_dup)
        return res

    def _tool_reorder_songs(self, c, args):
        self._require_online()
        w = self.window
        spm = self.spm
        if not w.editable_source():
            raise ToolError("Open an editable playlist in the center view first.")
        if not w.feed.complete:
            yield ("wait_until", lambda: w.feed.complete or w.offline, 25.0)
        if w.sort_order is not None or w.proxy.query:
            w.reset_tools()
        rows = self._resolve_rows(w.song_model, args.get("rows"))
        if not rows:
            raise ToolError("Specify at least one row to move.")
        total = w.song_model.rowCount()
        before = clamp(int(args["insert_before"]), 0, total)
        songs = [w.song_model.songs[r] for r in rows if w.song_model.songs[r]]
        start_pt = yield from self._select_in_view_gen(c, "center", rows, f"Moving {spm.plural(len(rows), 'song')}")
        end_pt, drop_line = self._table_drop_target(c, before)
        pixmap = self._drag_pixmap(songs)

        def on_move(_pt, u):
            self.overlay.drop_line = drop_line if u >= 0.25 else None

        self.overlay.badge = f"Moving to #{min(before + 1, total)}"
        yield ("drag", start_pt, end_pt, pixmap, on_move, lambda: w.drop_reorder(rows, before))
        yield ("wait_until", lambda: w.pending_writes == 0, 35.0)
        return {"moved_rows": rows, "insert_before": before, "total_songs": w.song_model.rowCount()}

    def _tool_remove_songs(self, c, args):
        self._require_online()
        w = self.window
        spm = self.spm
        if not (w.editable_source() or w.library == spm.LIKED):
            raise ToolError("Open an editable playlist or Liked Songs to remove tracks.")
        if not w.feed.complete:
            yield ("wait_until", lambda: w.feed.complete or w.offline, 25.0)
        rows = self._resolve_rows(w.song_model, args.get("rows"), args.get("uris"), w.page.table.selected_rows)
        yield from self._select_in_view_gen(c, "center", rows, "Selecting to remove")
        if not w.page.remove.isVisible():
            raise ToolError("Remove button is not available for these rows.")
        yield ("move", c.widget_point(w.page.remove), None, w.page.remove.text())
        yield ("press", False)
        w.remove_selected()
        yield ("wait_until", lambda: w.pending_writes == 0, 35.0)
        return {"removed_count": len(rows), "remaining_songs": w.song_model.rowCount()}

    def _tool_sort_playlist(self, c, args):
        self._require_connected()
        w = self.window
        spm = self.spm
        if not (w.editable_source() or w.library):
            raise ToolError("Open a playlist or library view before sorting.")
        if not w.feed.complete:
            yield ("wait_until", lambda: w.feed.complete or w.offline, 25.0)
        field = args["field"]
        idx = 0 if field == "Custom order" else (spm.SORT_FIELDS.index(field) + 1)
        yield ("move", c.widget_point(w.page.sort), None, f"Sort: {field}")
        yield ("press", False)
        if "descending" in args and args["descending"] is not None:
            w.page.set_descending(bool(args["descending"]))
        w.page.sort.setCurrentIndex(idx)
        w.preview_sort()
        if idx > 0 and "descending" in args and args["descending"] is not None:
            if w.page.direction.isVisible():
                yield ("move", c.widget_point(w.page.direction), None,
                       "Descending" if w.page.descending else "Ascending")
                yield ("press", False)

        saved = False
        if args.get("save") and idx > 0:
            self._require_online()
            if not w.editable_source():
                raise ToolError("Library views cannot have their sort order saved to Spotify.")
            order = list(w.sort_order or [])
            current = w.song_model.uris()
            yield ("move", c.widget_point(w.page.save_order), None, "Saving order")
            yield ("press", False)
            moves_count = len(spm.plan_moves(order))
            if not moves_count:
                w.cancel_preview()
                w.notify("The playlist is already in that order.", info=True)
            else:
                fast = False
                if not spm.replaceable(current) and moves_count > spm.MOVE_PROMPT:
                    buttons = [f"Keep Date added ({moves_count} requests, slower)"]
                    can_fast = spm.replace_safe(current)
                    if can_fast:
                        buttons.append("Fast (songs after the first 100 get today's Date added)")
                    dlg = spm.Dialog("Save order", w, buttons[0])
                    dlg.text(f"Saving this order takes {moves_count} requests to Spotify.")
                    fast_btn = None
                    if len(buttons) > 1:
                        fast_btn = PushButton(buttons[1])
                        dlg.buttonLayout.insertWidget(1, fast_btn, 1, Qt.AlignmentFlag.AlignVCenter)
                    cleanup = self._open_dialog_box(c, dlg)
                    yield ("pause", 0.22)
                    fast = bool(args.get("fast_mode", False)) and fast_btn is not None
                    btn = fast_btn if fast else dlg.yesButton
                    yield ("move", c.widget_point(btn), None, "Confirming save order")
                    yield ("press", False)
                    yield ("pause", 0.08)
                    cleanup()
                w.cancel_preview()
                w.reorder(order, "Saved the new order.", fast)
                yield ("wait_until", lambda: w.pending_writes == 0, 60.0)
                saved = True
        return {"field": field, "descending": bool(w.page.descending), "saved": saved}

    def _tool_deduplicate_playlist(self, c, args):
        self._require_online()
        w = self.window
        spm = self.spm
        if not w.editable_source():
            raise ToolError("Open an editable playlist first.")
        if not w.feed.complete:
            yield ("wait_until", lambda: w.feed.complete or w.offline, 25.0)
        btn = w.page.duplicates if w.page.duplicates.isVisible() else w.page.more
        yield ("move", c.widget_point(btn), None, "Finding duplicates")
        yield ("press", False)
        songs = list(w.song_model.songs)
        groups = spm.duplicate_groups(songs)
        if not groups:
            InfoBar.success("", "No duplicates found.", duration=3000, position=InfoBarPosition.TOP, parent=w)
            return {"duplicate_groups": 0, "removed_count": 0, "groups": []}

        keep_mode = args.get("keep") or "oldest"
        summary = []
        for g in groups:
            summary.append([{"row": r, "name": songs[r]["name"], "artists": songs[r]["artists"],
                             "album": songs[r]["album"], "added_at": songs[r]["added_at"]} for r in g])
        if args.get("dry_run"):
            return {"duplicate_groups": len(groups), "removed_count": 0, "groups": summary}

        dlg = spm.DuplicatesDialog(groups, songs, w)
        cleanup = self._open_dialog_box(c, dlg)
        yield ("pause", 0.22)
        for group, combo in zip(groups, dlg.choices):
            if keep_mode == "oldest":
                pick_idx = 0
            elif keep_mode == "newest":
                pick_idx = len(group) - 1
            elif keep_mode == "first":
                pick_idx = group.index(min(group))
            else:
                pick_idx = group.index(max(group))
            if combo.currentIndex() != pick_idx:
                yield ("move", c.widget_point(combo), None, f"Keeping {keep_mode}")
                yield ("press", False)
                combo.setCurrentIndex(pick_idx)
        rows = dlg.rows()
        yield ("move", c.widget_point(dlg.yesButton), None, "Removing duplicates")
        yield ("press", False)
        yield ("pause", 0.08)
        cleanup()
        if rows:
            w.remove_rows(rows, f"Removed {spm.plural(len(rows), 'duplicate')}.")
            yield ("wait_until", lambda: w.pending_writes == 0, 35.0)
        return {"duplicate_groups": len(groups), "removed_count": len(rows), "removed_rows": rows}

    def _tool_create_playlist(self, c, args):
        self._require_online()
        w = self.window
        spm = self.spm
        name = str(args["name"]).strip()
        if not name:
            raise ToolError("Playlist name cannot be empty.")
        description = str(args.get("description") or "").strip()[:300]
        collaborative = bool(args.get("collaborative", False))
        public = False if collaborative else bool(args.get("public", False))
        uris = [u.strip() for u in (args.get("uris") or [])
                if isinstance(u, str) and u.strip().startswith("spotify:track:")]

        yield ("move", c.widget_point(w.sidebar.new), None, "New playlist")
        yield ("press", False)
        dlg = spm.DetailsDialog("New playlist", {}, w, yes="Create")
        cleanup = self._open_dialog_box(c, dlg)
        yield ("pause", 0.22)

        yield ("move", c.widget_point(dlg.name), None, "Typing name")
        yield ("press", False)
        yield ("type", dlg.name, name, True)

        if description:
            yield ("move", c.widget_point(dlg.description), None, "Typing description")
            yield ("press", False)
            yield ("type", dlg.description, description, True)

        if collaborative != dlg.collaborative.isChecked():
            sw = dlg.collaborative.indicator if hasattr(dlg.collaborative, "indicator") else dlg.collaborative
            yield ("move", c.widget_point(sw), None, "Collaborative")
            yield ("press", False)
            dlg.collaborative.setChecked(collaborative)
        elif public != dlg.public.isChecked():
            sw = dlg.public.indicator if hasattr(dlg.public, "indicator") else dlg.public
            yield ("move", c.widget_point(sw), None, "Public")
            yield ("press", False)
            dlg.public.setChecked(public)

        values = dlg.values()
        yield ("move", c.widget_point(dlg.yesButton), None, "Creating playlist")
        yield ("press", False)
        yield ("pause", 0.08)
        cleanup()

        created_box = {"made": None}

        def run():
            made, undo = w.editor.create([(values["name"], uris, values["public"])])
            pid = made[0]["id"]
            extra = {k: values[k] for k in ("description", "collaborative") if values[k]}
            if extra:
                w.api.edit(pid, extra)
            return made, undo

        def on_done(made):
            created_box["made"] = made
            w.created(made, open_it=True)

        w.write(f"Created {values['name']}.", run, [], done=on_done)
        yield ("wait_until", lambda: w.pending_writes == 0, 35.0)
        made = created_box["made"] or []
        pid = made[0]["id"] if made else ""
        pl = w.sidebar_model.find(pid) if pid else None
        return {"created": self._serialize_playlist(pl) if pl else {"id": pid, "name": values["name"]},
                "initial_tracks": len(uris)}

    def _tool_edit_playlist_details(self, c, args):
        self._require_online()
        w = self.window
        spm = self.spm
        playlist = self._find_playlist(args.get("playlist"), owned_required=True)
        if not (w.source and w.source["id"] == playlist["id"]):
            yield from self._sidebar_click_key(c, ("playlist", playlist["id"]), f"Opening {playlist['name']}")
            yield ("wait_until", lambda: w.feed.complete or w.offline, 25.0)
            playlist = w.source or playlist

        btn = w.page.edit if w.page.edit.isVisible() else w.page.more
        yield ("move", c.widget_point(btn), None, "Edit details")
        yield ("press", False)

        old = {k: playlist[k] for k in ("name", "description", "public", "collaborative")}
        dlg = spm.DetailsDialog("Edit details", old, w, full=True)
        cleanup = self._open_dialog_box(c, dlg)
        yield ("pause", 0.22)

        if "name" in args and args["name"] is not None and str(args["name"]).strip() != old["name"]:
            new_name = str(args["name"]).strip()
            if not new_name:
                raise ToolError("Playlist name cannot be empty.")
            yield ("move", c.widget_point(dlg.name), None, "Updating name")
            yield ("press", False)
            yield ("type", dlg.name, new_name, True)

        if "description" in args and args["description"] is not None:
            new_desc = str(args["description"]).strip()[:300]
            if new_desc != old["description"]:
                yield ("move", c.widget_point(dlg.description), None, "Updating description")
                yield ("press", False)
                yield ("type", dlg.description, new_desc, True)

        if "collaborative" in args and args["collaborative"] is not None:
            want_collab = bool(args["collaborative"])
            if want_collab != dlg.collaborative.isChecked():
                sw = dlg.collaborative.indicator if hasattr(dlg.collaborative, "indicator") else dlg.collaborative
                yield ("move", c.widget_point(sw), None, "Toggling collaborative")
                yield ("press", False)
                dlg.collaborative.setChecked(want_collab)

        if "public" in args and args["public"] is not None and not dlg.collaborative.isChecked():
            want_pub = bool(args["public"])
            if want_pub != dlg.public.isChecked():
                sw = dlg.public.indicator if hasattr(dlg.public, "indicator") else dlg.public
                yield ("move", c.widget_point(sw), None, "Toggling public")
                yield ("press", False)
                dlg.public.setChecked(want_pub)

        new = dlg.values()
        changed = {k: v for k, v in new.items() if v != old[k]}
        yield ("move", c.widget_point(dlg.yesButton if changed else dlg.cancelButton), None,
               "Saving" if changed else "Closing")
        yield ("press", False)
        yield ("pause", 0.08)
        cleanup()

        if changed:
            before = {k: old[k] for k in changed}
            updated = dict(playlist, **changed)
            w.sidebar_model.update(updated)
            if w.source and w.source["id"] == playlist["id"]:
                w.source = updated
                w.update_header()
            pid = playlist["id"]
            w.write(f"Saved changes to {updated['name']}.", lambda: w.editor.edit(pid, before, changed), [pid])
            yield ("wait_until", lambda: w.pending_writes == 0, 35.0)
            playlist = w.sidebar_model.find(pid) or updated
        return {"changed": list(changed.keys()), "playlist": self._serialize_playlist(playlist)}

    def _tool_design_playlist_cover(self, c, args):
        self._require_online()
        w = self.window
        spm = self.spm
        playlist = self._find_playlist(args.get("playlist"), owned_required=True)
        if not (w.source and w.source["id"] == playlist["id"]):
            yield from self._sidebar_click_key(c, ("playlist", playlist["id"]), f"Opening {playlist['name']}")
            yield ("wait_until", lambda: w.feed.complete or w.offline, 25.0)
            playlist = w.source or playlist

        yield ("move", c.widget_point(w.page.more), None, "Opening cover editor")
        yield ("press", False)
        editor = spm.CoverEditor(playlist["name"], w)
        cleanup = self._open_dialog_box(c, editor)
        yield ("pause", 0.22)

        tab_order = ("templates", "background", "text", "shapes")

        def switch_cover_tab(key):
            idx = tab_order.index(key)
            if editor.pages.currentIndex() != idx:
                item = editor.tabs.items.get(key, editor.tabs)
                yield ("move", c.widget_point(item), None, key.capitalize())
                yield ("press", False)
                editor.tabs.setCurrentItem(key)
                editor.pages.setCurrentIndex(idx)
                yield ("pause", 0.06)

        if "template" in args and args["template"] is not None:
            yield from switch_cover_tab("templates")
            t_idx = clamp(int(args["template"]) - 1, 0, len(spm.COVER_TEMPLATES) - 1)
            swatch = editor.swatches[t_idx][0]
            yield ("move", c.widget_point(swatch), None, f"Design {t_idx + 1}")
            yield ("press", False)
            swatch.clicked.emit()

        bg_base = len(spm.COVER_TEMPLATES)
        grad_base = bg_base + len(spm.COVER_COLORS)
        ink_base = grad_base + len(spm.COVER_GRADIENTS)

        if any(k in args and args[k] is not None for k in ("solid_color", "gradient_index", "photo_path", "zoom", "darken")):
            yield from switch_cover_tab("background")
            if args.get("solid_color"):
                col = str(args["solid_color"]).strip().lower()
                if col in [x.lower() for x in spm.COVER_COLORS]:
                    c_idx = [x.lower() for x in spm.COVER_COLORS].index(col)
                    swatch = editor.swatches[bg_base + c_idx][0]
                    yield ("move", c.widget_point(swatch), None, "Picking color")
                    yield ("press", False)
                    swatch.clicked.emit()
                elif QColor(col).isValid():
                    editor.state["background"] = ("solid", (QColor(col).name(),))
                    editor.refresh()
            if "gradient_index" in args and args["gradient_index"] is not None:
                g_idx = clamp(int(args["gradient_index"]), 0, len(spm.COVER_GRADIENTS) - 1)
                swatch = editor.swatches[grad_base + g_idx][0]
                yield ("move", c.widget_point(swatch), None, "Picking gradient")
                yield ("press", False)
                swatch.clicked.emit()
            if args.get("photo_path"):
                p = Path(str(args["photo_path"])).expanduser()
                if not p.is_file():
                    raise ToolError(f"Photo file not found: {p}")
                reader = QImageReader(str(p))
                reader.setAutoTransform(True)
                img = reader.read()
                if img.isNull():
                    raise ToolError("That file could not be decoded as an image.")
                side = min(img.width(), img.height())
                if side > 1600:
                    img = img.scaled(round(img.width() * 1600 / side), round(img.height() * 1600 / side),
                                     Qt.AspectRatioMode.IgnoreAspectRatio, Qt.TransformationMode.SmoothTransformation)
                editor.state.update(photo=img, zoom=100, pan=QPointF(0, 0))
                editor.zoom.setValue(100)
                editor.refresh()
                yield ("pause", 0.10)
            if "zoom" in args and args["zoom"] is not None and editor.state["photo"] is not None:
                z = clamp(int(args["zoom"]), 100, 300)
                yield ("move", c.widget_point(editor.zoom.handle), None, "Adjusting zoom")
                yield ("slider", editor.zoom, z, None)
            if "darken" in args and args["darken"] is not None and editor.state["photo"] is not None:
                dk = clamp(int(args["darken"]), 0, 80)
                yield ("move", c.widget_point(editor.darken.handle), None, "Adjusting darken")
                yield ("slider", editor.darken, dk, None)
            if editor.state["photo"] is not None and (args.get("pan_x") or args.get("pan_y")):
                dx = float(args.get("pan_x") or 0.0)
                dy = float(args.get("pan_y") or 0.0)
                p0 = c.widget_point(editor.preview, jitter=0.0)
                p1 = clamp_point(QPointF(p0.x() + clamp(dx * 0.35, -90, 90),
                                         p0.y() + clamp(dy * 0.35, -90, 90)), w.rect(), 20.0)
                yield ("move", p0, None, "Framing photo")
                yield ("press", False)
                yield ("move", p1, 0.28, "Panning photo")
                editor.pan_by(QPointF(dx, dy))

        if any(k in args and args[k] is not None for k in ("text", "font_style", "font_size", "text_color", "valign", "align")):
            yield from switch_cover_tab("text")
            if "text" in args and args["text"] is not None:
                yield ("move", c.widget_point(editor.text_box), None, "Typing cover text")
                yield ("press", False)
                yield ("type", editor.text_box, str(args["text"]), True)
            if args.get("font_style"):
                labels = [lbl for lbl, _, _ in spm.COVER_FONTS]
                if args["font_style"] in labels:
                    f_idx = labels.index(args["font_style"])
                    yield ("move", c.widget_point(editor.font_box), None, f"Font: {args['font_style']}")
                    yield ("press", False)
                    editor.font_box.setCurrentIndex(f_idx)
            if "font_size" in args and args["font_size"] is not None:
                sz = clamp(int(args["font_size"]), 40, 160)
                yield ("move", c.widget_point(editor.size_slider.handle), None, "Adjusting text size")
                yield ("slider", editor.size_slider, sz, None)
            if args.get("text_color"):
                tc = str(args["text_color"]).strip().lower()
                low_inks = [x.lower() for x in spm.COVER_INKS]
                if tc in low_inks:
                    swatch = editor.swatches[ink_base + low_inks.index(tc)][0]
                    yield ("move", c.widget_point(swatch), None, "Text color")
                    yield ("press", False)
                    swatch.clicked.emit()
                elif QColor(tc).isValid():
                    editor.set_value("color", QColor(tc).name())
            if args.get("valign") in ("top", "middle", "bottom"):
                vkey = args["valign"]
                v_item = editor.valign.items.get(vkey, editor.valign)
                yield ("move", c.widget_point(v_item), None, f"Position: {vkey}")
                yield ("press", False)
                editor.set_value("valign", vkey)
            if args.get("align") in ("left", "center", "right"):
                akey = args["align"]
                a_item = editor.align.items.get(akey, editor.align)
                yield ("move", c.widget_point(a_item), None, f"Align: {akey}")
                yield ("press", False)
                editor.set_value("align", akey)

        if args.get("shape") in spm.COVER_SHAPES:
            yield from switch_cover_tab("shapes")
            s_idx = spm.COVER_SHAPES.index(args["shape"])
            tile = editor.shape_tiles[s_idx]
            yield ("move", c.widget_point(tile), None, f"Shape: {args['shape']}")
            yield ("press", False)
            tile.clicked.emit()

        yield ("pause", 0.18)
        rendered = editor.image()
        data = spm.cover_jpeg(rendered)
        yield ("move", c.widget_point(editor.yesButton), None, "Saving cover")
        yield ("press", False)
        yield ("pause", 0.08)
        cleanup()

        pid = playlist["id"]

        def run():
            w.api.upload_cover(pid, data)
            time.sleep(2)

        w.write(f"Changed the cover of {playlist['name']}.", run, [pid], busy="Uploading the cover")
        yield ("wait_until", lambda: w.pending_writes == 0, 45.0)
        return {"playlist": self._serialize_playlist(w.sidebar_model.find(pid) or playlist), "cover_uploaded": True}

    def _check_picklist_items_gen(self, c, pick, target_ids):
        lw = pick.list
        wanted = set(target_ids)
        for i, pl in enumerate(pick.playlists):
            should_check = pl["id"] in wanted
            currently = lw.item(i).checkState() == Qt.CheckState.Checked
            if should_check != currently:
                m_idx = lw.model().index(i, 0)
                pt = yield ("scroll_view", lw, m_idx)
                rect = lw.visualRect(m_idx)
                cb_local = QPoint(rect.left() + 18, rect.center().y())
                cb_pt = clamp_point(QPointF(lw.viewport().mapTo(self.window, cb_local)), self.window.rect(), 10.0)
                yield ("move", cb_pt if rect.isValid() else pt, None, f"Selecting {pl['name']}")
                yield ("press", False)
                lw.item(i).setCheckState(Qt.CheckState.Checked if should_check else Qt.CheckState.Unchecked)

    def _tool_merge_playlists(self, c, args):
        self._require_online()
        w = self.window
        spm = self.spm
        name = str(args["name"]).strip()
        if not name:
            raise ToolError("Merged playlist name cannot be empty.")
        refs = args["playlists"]
        chosen_pls = []
        seen_ids = set()
        for ref in refs:
            pl = self._find_playlist(ref, editable_required=True)
            if pl["id"] not in seen_ids:
                seen_ids.add(pl["id"])
                chosen_pls.append(pl)
        if len(chosen_pls) < 2:
            raise ToolError("Pick at least 2 distinct editable playlists to merge.")

        yield ("move", c.widget_point(w.sidebar.new), None, "Merge playlists")
        yield ("press", False)
        dlg = spm.MergeDialog(w.sidebar_model.editable_playlists(), w)
        cleanup = self._open_dialog_box(c, dlg)
        yield ("pause", 0.22)

        yield ("move", c.widget_point(dlg.name), None, "Typing merged name")
        yield ("press", False)
        yield ("type", dlg.name, name, True)

        yield from self._check_picklist_items_gen(c, dlg.pick, seen_ids)

        skip = bool(args.get("skip_duplicates", True))
        if dlg.skip.isChecked() != skip:
            yield ("move", c.widget_point(dlg.skip), None, "Skip duplicates")
            yield ("press", False)
            dlg.skip.setChecked(skip)

        chosen = dlg.chosen()
        yield ("move", c.widget_point(dlg.yesButton), None, "Merging")
        yield ("press", False)
        yield ("pause", 0.08)
        cleanup()

        created_box = {"made": None}

        def run():
            uris = []
            for pl in chosen:
                uris += [u for u in w.api.all_uris(pl["id"]) if spm.replace_safe([u])]
            if skip:
                uris = list(dict.fromkeys(uris))
            return w.editor.create([(name, uris, False)])

        def on_done(made):
            created_box["made"] = made
            w.created(made)

        w.write(f"Created {name}.", run, [], done=on_done, busy="Merging playlists")
        yield ("wait_until", lambda: w.pending_writes == 0, 60.0)
        made = created_box["made"] or []
        pid = made[0]["id"] if made else ""
        pl = w.sidebar_model.find(pid) if pid else None
        return {"created": self._serialize_playlist(pl) if pl else {"id": pid, "name": name},
                "merged_from": [p["name"] for p in chosen]}

    def _tool_split_playlist(self, c, args):
        self._require_online()
        w = self.window
        spm = self.spm
        playlist = self._find_playlist(args.get("playlist"), editable_required=True)
        if playlist["total"] < 2:
            raise ToolError("A playlist needs at least 2 songs to split.")
        if not (w.source and w.source["id"] == playlist["id"]):
            yield from self._sidebar_click_key(c, ("playlist", playlist["id"]), f"Opening {playlist['name']}")
            yield ("wait_until", lambda: w.feed.complete or w.offline, 25.0)
            playlist = w.source or playlist

        yield ("move", c.widget_point(w.page.more), None, "Split playlist")
        yield ("press", False)
        dlg = spm.SplitDialog(playlist, w)
        cleanup = self._open_dialog_box(c, dlg)
        yield ("pause", 0.22)

        size = clamp(int(args["songs_per_playlist"]), 1, max(1, playlist["total"] - 1))
        yield ("move", c.widget_point(dlg.size), None, f"{size} per playlist")
        yield ("press", False)
        dlg.size.setValue(size)
        yield ("pause", 0.12)

        fetch = w.playlist_songs(playlist["id"])
        yield ("move", c.widget_point(dlg.yesButton), None, "Splitting")
        yield ("press", False)
        yield ("pause", 0.08)
        cleanup()

        created_box = {"made": None}

        def run():
            uris = [s["uri"] for s in fetch() if spm.addable(s)]
            return w.editor.create([(f"{playlist['name']} ({n})", part, playlist["public"])
                                    for n, part in enumerate(spm.chunks(uris, size), 1)])

        def on_done(made):
            created_box["made"] = made
            w.created(made, open_it=False)

        w.write(f"Split {playlist['name']}.", run, [], done=on_done, busy="Splitting the playlist")
        yield ("wait_until", lambda: w.pending_writes == 0, 60.0)
        made = created_box["made"] or []
        return {"source": playlist["name"], "parts_created": len(made),
                "playlists": [{"id": m["id"], "name": m.get("name", "")} for m in made]}

    def _tool_add_to_many(self, c, args):
        self._require_online()
        w = self.window
        spm = self.spm
        origin = args.get("from_origin") or "center"
        model = w.song_model if origin == "center" else w.pane_model
        fallback = w.page.table.selected_rows if origin == "center" else w.pane.selected_rows
        rows = self._resolve_rows(model, args.get("rows"), args.get("uris"), fallback)
        songs = [model.songs[r] for r in rows if model.songs[r] and spm.addable(model.songs[r])]
        if not songs:
            raise ToolError("No addable songs selected.")

        exclude = (w.source["id"] if w.source else None) if origin == "center" else None
        target_pls = []
        target_ids = set()
        for ref in args["targets"]:
            pl = self._find_playlist(ref, editable_required=True)
            if pl["id"] != exclude and pl["id"] not in target_ids:
                target_ids.add(pl["id"])
                target_pls.append(pl)
        if not target_pls:
            raise ToolError("No valid target playlists specified.")

        yield from self._select_in_view_gen(c, origin, rows, "Selecting songs")
        if origin == "center" and w.page.copy_to.isVisible():
            yield ("move", c.widget_point(w.page.copy_to), None, "Add to playlists")
            yield ("press", False)

        avail = [p for p in w.sidebar_model.editable_playlists() if p["id"] != exclude]
        dlg = spm.TargetsDialog(avail, len(songs), w)
        cleanup = self._open_dialog_box(c, dlg)
        yield ("pause", 0.22)

        yield from self._check_picklist_items_gen(c, dlg.pick, target_ids)
        skip = bool(args.get("skip_existing", True))
        if dlg.skip.isChecked() != skip:
            yield ("move", c.widget_point(dlg.skip), None, "Skip existing")
            yield ("press", False)
            dlg.skip.setChecked(skip)

        targets = dlg.pick.chosen()
        yield ("move", c.widget_point(dlg.yesButton), None, dlg.yesButton.text())
        yield ("press", False)
        yield ("pause", 0.08)
        cleanup()

        by_uri = {s["uri"]: s for s in songs}
        uris = list(by_uri) if skip else [s["uri"] for s in songs]
        open_id = w.source["id"] if w.editable_source() else None
        ids = [p["id"] for p in targets]
        if open_id in ids and not w.feed.complete:
            yield ("wait_until", lambda: w.feed.complete or w.offline, 25.0)
        current = None
        if open_id in ids:
            current = w.song_model.uris()
            batch = [u for u in uris if not (skip and u in set(current))]
            if batch:
                stamp = spm.now_stamp()
                w.cancel_preview()
                w.song_model.insert(len(current), [dict(by_uri[u], added_at=stamp, added_by=w.user_id) for u in batch])
                w.pane_model.set_in_playlist(w.song_model.uris())
                w.update_header()

        stats = {"changed": 0, "skipped": 0}

        def run():
            undos, changed, skipped = [], 0, 0
            for pid in ids:
                have = set(current) if pid == open_id else set(w.api.all_uris(pid)) if skip else set()
                batch = [u for u in uris if not (skip and u in have)]
                skipped += len(uris) - len(batch)
                if batch:
                    undos.append(w.editor.add(pid, batch, current if pid == open_id else None))
                    changed += 1
            undo = (lambda: [step() for step in reversed(undos)]) if undos else None
            return (changed, skipped), undo

        def on_done(res):
            changed, skipped = res
            stats["changed"], stats["skipped"] = changed, skipped
            if not changed:
                w.notify("Nothing to add. Those songs are already in every playlist you picked.", bool(w.undo_stack))
            else:
                text = f"Added {spm.plural(len(uris), 'song')} to {spm.plural(changed, 'playlist')}."
                if skipped:
                    text += f" Skipped {skipped} that {'was' if skipped == 1 else 'were'} already there."
                w.notify(text, True)

        w.write(f"Added songs to {spm.plural(len(ids), 'playlist')}.", run, ids, done=on_done,
                busy="Adding songs" if len(ids) > 3 else None)
        yield ("wait_until", lambda: w.pending_writes == 0, 60.0)
        return {"playlists_updated": stats["changed"], "duplicates_skipped": stats["skipped"],
                "targets": [p["name"] for p in targets]}

    def _tool_import_songs(self, c, args):
        self._require_online()
        w = self.window
        spm = self.spm
        policy = args.get("unmatched_policy") or "best_match"

        if args.get("csv_path"):
            p = Path(str(args["csv_path"])).expanduser()
            if not p.is_file():
                raise ToolError(f"CSV file not found: {p}")
            entries = spm.read_csv(str(p))
            if not entries:
                raise ToolError("No songs were found in that CSV file.")
            name = str(args.get("name") or p.stem).strip() or p.stem
            yield ("move", c.widget_point(w.sidebar.new), None, f"Importing {p.name}")
            yield ("press", False)
        else:
            name = str(args.get("name") or "").strip()
            raw_lines = args.get("lines") or []
            if not name or not raw_lines:
                raise ToolError("Provide 'name' and 'lines' (or 'csv_path').")
            yield ("move", c.widget_point(w.sidebar.new), None, "Import list")
            yield ("press", False)
            dlg = spm.PasteDialog(w)
            cleanup = self._open_dialog_box(c, dlg)
            yield ("pause", 0.22)
            yield ("move", c.widget_point(dlg.name), None, "Typing playlist name")
            yield ("press", False)
            yield ("type", dlg.name, name, True)
            text_blob = "\n".join(str(x).strip() for x in raw_lines if str(x).strip())
            yield ("move", c.widget_point(dlg.lines), None, "Pasting song list")
            yield ("press", False)
            yield ("type", dlg.lines, text_blob, True)
            entries = []
            for ln in text_blob.splitlines():
                s = ln.strip()
                if s.startswith("spotify:track:"):
                    entries.append(s)
                else:
                    parsed = spm.parse_line(s)
                    if parsed:
                        entries.append(parsed)
            yield ("move", c.widget_point(dlg.yesButton), None, "Finding songs")
            yield ("press", False)
            yield ("pause", 0.08)
            cleanup()
            if not entries:
                raise ToolError("No valid song lines provided.")

        resolved = {i: e for i, e in enumerate(entries) if isinstance(e, str)}
        lookups = [(i, e) for i, e in enumerate(entries) if isinstance(e, tuple)]
        unsure = []
        state = {"left": len(lookups)}
        for idx, (artist, title) in lookups:
            def done_match(songs, i=idx, a=artist, t=title):
                exact = next((s for s in songs if spm.is_sure(a, t, s)), None)
                if exact:
                    resolved[i] = exact["uri"]
                else:
                    unsure.append((i, f"{a} - {t}" if a else t, songs))
                state["left"] -= 1

            def fail_match(_err, i=idx, a=artist, t=title):
                unsure.append((i, f"{a} - {t}" if a else t, []))
                state["left"] -= 1

            w.jobs.submit(lambda a=artist, t=title: w.match(a, t), done_match, fail_match, priority=2)

        if lookups:
            yield ("wait_until", lambda: state["left"] == 0, 45.0)

        skipped_lines = []
        if unsure:
            ordered_unsure = sorted(unsure, key=lambda x: x[0])
            rev = spm.ReviewDialog(ordered_unsure, w)
            rcleanup = self._open_dialog_box(c, rev)
            yield ("pause", 0.22)
            for (idx, line_txt, candidates), combo in zip(ordered_unsure, rev.choices):
                want_idx = 1 if (policy == "best_match" and candidates) else 0
                if combo.currentIndex() != want_idx:
                    yield ("move", c.widget_point(combo), None, "Reviewing matches")
                    yield ("press", False)
                    combo.setCurrentIndex(want_idx)
                if want_idx == 0:
                    skipped_lines.append(line_txt)
            resolved.update(rev.resolved())
            yield ("move", c.widget_point(rev.yesButton), None, "Creating playlist")
            yield ("press", False)
            yield ("pause", 0.08)
            rcleanup()

        uris = [resolved[i] for i in sorted(resolved)]
        if not uris:
            raise ToolError("None of the songs could be matched on Spotify.")

        created_box = {"made": None}

        def on_done(made):
            created_box["made"] = made
            w.created(made)

        w.write(f"Created {name} with {spm.plural(len(uris), 'song')}.",
                lambda: w.editor.create([(name, uris, False)]), [], done=on_done, busy="Creating the playlist")
        yield ("wait_until", lambda: w.pending_writes == 0, 45.0)
        made = created_box["made"] or []
        pid = made[0]["id"] if made else ""
        pl = w.sidebar_model.find(pid) if pid else None
        return {
            "playlist": self._serialize_playlist(pl) if pl else {"id": pid, "name": name},
            "imported_tracks": len(uris),
            "skipped_lines": skipped_lines,
        }

    def _safe_csv_path(self, raw_path, playlist_name):
        spm = self.spm
        safe = spm.safe_filename(playlist_name)
        home = Path.home().resolve()
        if not raw_path:
            target = (home / "Documents" / f"{safe}.csv").resolve()
        else:
            target = Path(str(raw_path)).expanduser().resolve()
        if target.suffix.lower() != ".csv":
            raise ToolError("Export path must end with .csv")
        try:
            rel = target.relative_to(home)
        except ValueError as exc:
            raise ToolError("CSV export path must be inside your user profile folder.") from exc
        top_part = rel.parts[0].lower() if rel.parts else ""
        if top_part in {".ssh", ".claude", ".codex", ".gemini", "appdata"}:
            raise ToolError("Cannot export CSV into protected configuration directories.")
        target.parent.mkdir(parents=True, exist_ok=True)
        return target

    def _tool_export_csv(self, c, args):
        self._require_connected()
        w = self.window
        spm = self.spm
        playlist = self._find_playlist(args.get("playlist"), editable_required=True)
        target = self._safe_csv_path(args.get("output_path"), playlist["name"])
        if w.source and w.source["id"] == playlist["id"]:
            yield ("move", c.widget_point(w.page.more), None, "Exporting CSV")
            yield ("press", False)
        else:
            s_row = w.sidebar_model.row_of(("playlist", playlist["id"]))
            if s_row >= 0:
                pt = yield ("scroll_view", w.sidebar.view, w.sidebar_model.index(s_row, 0))
                yield ("move", pt, None, "Exporting CSV")
                yield ("press", False)

        fetch = w.playlist_songs(playlist["id"])
        box = {"count": 0, "err": None, "done": False}

        def run():
            songs = [s for s in fetch() if s]
            spm.write_csv(str(target), songs)
            return len(songs)

        w.jobs.submit(run,
                      lambda cnt: (box.update(count=cnt, done=True),
                                   w.notify(f"Exported {spm.plural(cnt, 'song')} to {target.name}.")),
                      lambda err: box.update(err=err, done=True), priority=0)
        yield ("wait_until", lambda: box["done"], 35.0)
        if box["err"] is not None:
            raise box["err"]
        return {"playlist": playlist["name"], "path": str(target), "songs_exported": box["count"]}

    def _tool_save_library(self, c, args):
        self._require_online()
        w = self.window
        spm = self.spm
        key = args["library"]
        yield from self._sidebar_click_key(c, ("library", key), f"Opening {spm.LIBRARY_NAMES[key]}")
        yield ("wait_until", lambda: w.feed.complete or w.offline, 25.0)
        if key == spm.TOP and args.get("top_range"):
            r_idx = next((i for i, (k, _) in enumerate(spm.TOP_RANGES) if k == args["top_range"]), None)
            if r_idx is not None and w.page.range.currentIndex() != r_idx:
                yield ("move", c.widget_point(w.page.range), None, "Changing range")
                yield ("press", False)
                w.page.range.setCurrentIndex(r_idx)
                yield ("wait_until", lambda: w.feed.complete or w.offline, 25.0)

        btn = w.page.save_as if w.page.save_as.isVisible() else w.page.more
        yield ("move", c.widget_point(btn), None, "Save as playlist")
        yield ("press", False)

        default = {spm.LIKED: "My Liked Songs",
                   spm.TOP: f"My top tracks, {w.page.range.currentText().lower()}",
                   spm.RECENT: "Recently played"}[key]
        dlg = spm.LibraryDialog(key, default, w)
        cleanup = self._open_dialog_box(c, dlg)
        yield ("pause", 0.22)

        wanted_name = str(args.get("name") or default).strip() or default
        if wanted_name != dlg.name.text():
            yield ("move", c.widget_point(dlg.name), None, "Typing playlist name")
            yield ("press", False)
            yield ("type", dlg.name, wanted_name, True)

        if key == spm.LIKED and args.get("newest_limit"):
            lim = clamp(int(args["newest_limit"]), 1, 10000)
            yield ("move", c.widget_point(dlg.only), None, "Newest songs limit")
            yield ("press", False)
            dlg.only.setChecked(True)
            yield ("move", c.widget_point(dlg.newest), None, f"Limit: {lim}")
            yield ("press", False)
            dlg.newest.setValue(lim)

        limit = dlg.limit()
        yield ("move", c.widget_point(dlg.yesButton), None, "Creating playlist")
        yield ("press", False)
        yield ("pause", 0.08)
        cleanup()

        songs = list(w.song_model.songs) if w.library == key and w.feed.complete else None
        time_range = spm.TOP_RANGES[w.page.range.currentIndex()][0]
        created_box = {"made": None}

        def run():
            data = songs
            if data is None:
                data = (spm.collect(w.api.liked) if key == spm.LIKED else
                        spm.collect(lambda o: w.api.top(time_range, o)) if key == spm.TOP else
                        [spm.song_from_item(it) for it in w.api.recent().get("items") or []])
            uris = list(dict.fromkeys(s["uri"] for s in data if spm.addable(s)))
            return w.editor.create([(wanted_name, uris[:limit] if limit else uris, False)])

        def on_done(made):
            created_box["made"] = made
            w.created(made)

        w.write(f"Created {wanted_name}.", run, [], done=on_done, busy="Creating the playlist")
        yield ("wait_until", lambda: w.pending_writes == 0, 45.0)
        made = created_box["made"] or []
        pid = made[0]["id"] if made else ""
        pl = w.sidebar_model.find(pid) if pid else None
        return {"created": self._serialize_playlist(pl) if pl else {"id": pid, "name": wanted_name}}

    def _tool_like_songs(self, c, args):
        self._require_online()
        w = self.window
        spm = self.spm
        liked = bool(args["liked"])
        target = args.get("target")

        if target == "playing":
            if not w.player_song:
                raise ToolError("No Spotify track is currently playing.")
            yield ("move", c.widget_point(w.player.like), None, "Like" if liked else "Unlike")
            yield ("press", False)
            w.set_liked([w.player_song], liked)
            w.player.set_liked(liked)
            yield ("wait_until", lambda: w.pending_writes == 0, 25.0)
            return {"liked": liked, "count": 1, "uris": [w.player_song["uri"]]}

        if args.get("uris") and not target and not args.get("rows"):
            songs = [{"uri": u.strip()} for u in args["uris"] if isinstance(u, str) and u.strip().startswith("spotify:track:")]
            if not songs:
                raise ToolError("No valid spotify:track: URIs provided.")
            s_row = w.sidebar_model.row_of(("library", spm.LIKED))
            if s_row >= 0:
                pt = yield ("scroll_view", w.sidebar.view, w.sidebar_model.index(s_row, 0))
                yield ("move", pt, None, "Updating Liked Songs")
                yield ("press", False)
            w.set_liked(songs, liked)
            yield ("wait_until", lambda: w.pending_writes == 0, 25.0)
            return {"liked": liked, "count": len(songs), "uris": [s["uri"] for s in songs]}

        origin = target or "center"
        model = w.song_model if origin == "center" else w.pane_model
        fallback = w.page.table.selected_rows if origin == "center" else w.pane.selected_rows
        rows = self._resolve_rows(model, args.get("rows"), args.get("uris"), fallback)
        songs = [model.songs[r] for r in rows if model.songs[r] and spm.addable(model.songs[r])]
        if not songs:
            raise ToolError("No valid songs found to like or unlike.")
        yield from self._select_in_view_gen(c, origin, rows, "Like" if liked else "Unlike")
        w.set_liked(songs, liked)
        yield ("wait_until", lambda: w.pending_writes == 0, 25.0)
        return {"liked": liked, "count": len(songs), "uris": [s["uri"] for s in songs]}

    def _tool_delete_playlists(self, c, args):
        self._require_online()
        w = self.window
        spm = self.spm
        if not w.store.get("mcp_allow_delete", False):
            raise ToolError("Deleting playlists via MCP is disabled. Turn on 'Allow deleting playlists' in Account > AI control (MCP) to allow this.")
        playlists = []
        seen = set()
        for ref in args["playlists"]:
            pl = self._find_playlist(ref)
            if pl["id"] not in seen:
                seen.add(pl["id"])
                playlists.append(pl)

        first_row = w.sidebar_model.row_of(("playlist", playlists[0]["id"]))
        if first_row >= 0:
            pt = yield ("scroll_view", w.sidebar.view, w.sidebar_model.index(first_row, 0))
            yield ("move", pt, None, f"Selecting {playlists[0]['name']}")
            yield ("press", False)

        own = [p for p in playlists if w.sidebar_model.owned(p)]
        others = [p for p in playlists if not w.sidebar_model.owned(p)]
        title = ("Delete playlist?" if own else "Remove from your library?") if len(playlists) == 1 else (
            f"{'Delete' if own else 'Remove'} {spm.plural(len(playlists), 'playlist')}?")
        label = (f"{'Deleted' if own else 'Removed'} {playlists[0]['name']}." if len(playlists) == 1 else
                 f"{'Deleted' if own else 'Removed'} {spm.plural(len(playlists), 'playlist')}.")
        parts = []
        if own:
            parts.append(f"Spotify removes {spm.quoted_names(own)} from your library.")
        if others:
            parts.append(f"{spm.quoted_names(others)} will be removed from your library.")
        box = MessageBox(title, "\n\n".join(parts), w)
        box.yesButton.setText("Delete" if own else "Remove")
        box.cancelButton.setText("Cancel")
        cleanup = self._open_dialog_box(c, box)
        yield ("pause", 0.24)
        yield ("move", c.widget_point(box.yesButton), None, box.yesButton.text())
        yield ("press", False)
        yield ("pause", 0.08)
        cleanup()

        ids = [p["id"] for p in playlists]
        for pid in ids:
            w.sidebar_model.remove(pid)
            w.members.pop(pid, None)
        if w.source and w.source["id"] in ids:
            w.source_key = None
            w.open_first()

        def run():
            undos = [w.editor.delete(pid) for pid in ids]
            return lambda: [u() for u in reversed(undos)]

        w.write(label, run, [], done=lambda _: w.save_playlists())
        yield ("wait_until", lambda: w.pending_writes == 0, 35.0)
        return {"deleted": [{"id": p["id"], "name": p["name"]} for p in playlists]}

    def _tool_undo(self, c, _args):
        self._require_online()
        w = self.window
        if not w.undo_stack:
            raise ToolError("Nothing to undo.")
        top_label = w.undo_stack[-1][0]
        undo_btn = None
        if w.notice_bar is not None and w.notice_bar.isVisible():
            for child in w.notice_bar.findChildren(PushButton):
                if child.text() == "Undo" and child.isVisible():
                    undo_btn = child
                    break
        if undo_btn is not None:
            yield ("move", c.widget_point(undo_btn), None, "Clicking Undo")
            yield ("press", False)
        else:
            yield ("move", c.widget_point(w.page.name), None, "Undoing last change")
            yield ("press", False)
        w.undo()
        yield ("wait_until", lambda: w.pending_writes == 0, 35.0)
        return {"undone": top_label, "undo_remaining": len(w.undo_stack)}

    def _tool_refresh_library(self, c, _args):
        self._require_online()
        w = self.window
        yield ("move", c.widget_point(w.sidebar.settings), None, "Refreshing library")
        yield ("press", False)
        w.refresh_now()
        w.poll_player()
        yield ("pause", 0.4)
        yield ("wait_until", lambda: w.playlists_ready and not w.player_polling, 20.0)
        return self._state_snapshot()

    def _tool_control_playback(self, c, args):
        self._require_online()
        w = self.window
        spm = self.spm
        action = args["action"]

        if action == "play_open":
            if not w.page.play.isVisible():
                raise ToolError("Open a playlist or library view first.")
            yield ("move", c.widget_point(w.page.play), None, "Play")
            yield ("press", False)
            w.play_all()
            yield ("pause", 0.9)
            return self._playback_snapshot()

        if action == "play_row":
            origin = args.get("origin") or "center"
            row = int(args.get("row", 0))
            model = w.song_model if origin == "center" else w.pane_model
            rows = self._resolve_rows(model, [row])
            pt = yield from self._select_in_view_gen(c, origin, rows, "Playing song")
            yield ("move", pt, 0.14, "Double-clicking to play")
            yield ("press", True)
            w.play_from(origin, rows[0])
            yield ("pause", 0.9)
            return self._playback_snapshot()

        if action == "queue":
            if args.get("uris") and not args.get("origin") and not args.get("rows"):
                songs = [{"uri": u.strip()} for u in args["uris"]
                         if isinstance(u, str) and u.strip().startswith("spotify:track:")]
            else:
                origin = args.get("origin") or "center"
                model = w.song_model if origin == "center" else w.pane_model
                fallback = w.page.table.selected_rows if origin == "center" else w.pane.selected_rows
                rows = self._resolve_rows(model, args.get("rows"), args.get("uris"), fallback)
                yield from self._select_in_view_gen(c, origin, rows, "Adding to queue")
                songs = [model.songs[r] for r in rows if model.songs[r] and spm.addable(model.songs[r])]
            if not songs:
                raise ToolError("No addable songs to queue.")
            w.queue_songs(songs)
            yield ("pause", 0.4)
            return {"queued": len(songs)}

        if action == "devices":
            yield ("move", c.widget_point(w.player.device), None, "Checking devices")
            yield ("press", False)
            box = {"devices": [], "err": None, "done": False}
            w.jobs.submit(w.api.devices,
                          lambda d: box.update(devices=d, done=True),
                          lambda e: box.update(err=e, done=True), priority=0)
            yield ("wait_until", lambda: box["done"], 15.0)
            if box["err"] is not None:
                raise box["err"]
            return {"devices": box["devices"]}

        if action == "transfer":
            ref = str(args.get("device") or "").strip()
            if not ref:
                raise ToolError("Provide 'device' (ID or name) for transfer.")
            yield ("move", c.widget_point(w.player.device), None, f"Switching to {ref}")
            yield ("press", False)
            box = {"devices": [], "err": None, "done": False}
            w.jobs.submit(w.api.devices,
                          lambda d: box.update(devices=d, done=True),
                          lambda e: box.update(err=e, done=True), priority=0)
            yield ("wait_until", lambda: box["done"], 15.0)
            if box["err"] is not None:
                raise box["err"]
            devices = box["devices"]
            target_dev = (next((d for d in devices if d.get("id") == ref), None)
                          or next((d for d in devices if (d.get("name") or "").casefold() == ref.casefold()), None)
                          or next((d for d in devices if ref.casefold() in (d.get("name") or "").casefold()), None))
            if not target_dev or not target_dev.get("id"):
                raise ToolError(f"Spotify device not found: {ref}")
            playing = bool((w.playback or {}).get("is_playing"))
            w.player_do(lambda: w.api.transfer(target_dev["id"], playing))
            yield ("pause", 0.9)
            return {"transferred_to": target_dev.get("name"), "device_id": target_dev["id"]}

        if not w.playback:
            w.poll_player()
            yield ("wait_until", lambda: not w.player_polling, 10.0)
        if not w.playback:
            raise ToolError("No active Spotify playback session. Open Spotify on a device or use play_open / play_row.")

        if action in ("toggle", "pause", "resume"):
            is_playing = bool(w.playback.get("is_playing"))
            yield ("move", c.widget_point(w.player.play), None,
                   "Pause" if (action == "pause" or (action == "toggle" and is_playing)) else "Play")
            yield ("press", False)
            if action == "toggle" or (action == "pause" and is_playing) or (action == "resume" and not is_playing):
                w.toggle_playback()
            return self._playback_snapshot()

        if action in ("next", "previous"):
            forward = action == "next"
            btn = w.player.next if forward else w.player.previous
            yield ("move", c.widget_point(btn), None, "Next" if forward else "Previous")
            yield ("press", False)
            w.player_do(lambda: w.api.skip(forward))
            yield ("pause", 0.85)
            return self._playback_snapshot()

        if action == "seek":
            pos = clamp(int(args.get("position_ms", 0)), 0, max(1, w.track_length()))
            yield ("move", c.widget_point(w.player.seek.handle), None, f"Seeking to {spm.format_length(pos)}")
            yield ("slider", w.player.seek, pos, w.seek_to)
            return self._playback_snapshot()

        if action == "volume":
            vol = clamp(int(args.get("volume_percent", 50)), 0, 100)
            yield ("move", c.widget_point(w.player.volume.handle), None, f"Volume {vol}%")
            yield ("slider", w.player.volume, vol, w.change_volume)
            return self._playback_snapshot()

        if action == "mute":
            yield ("move", c.widget_point(w.player.mute), None, "Mute / Unmute")
            yield ("press", False)
            w.toggle_mute()
            return self._playback_snapshot()

        if action == "shuffle":
            want = args.get("shuffle_on")
            cur = bool(w.playback.get("shuffle_state"))
            yield ("move", c.widget_point(w.player.shuffle), None, "Shuffle")
            yield ("press", False)
            if want is None or bool(want) != cur:
                w.toggle_shuffle()
            return self._playback_snapshot()

        if action == "repeat":
            want = args.get("repeat_mode")
            yield ("move", c.widget_point(w.player.repeat), None, "Repeat")
            if want is None:
                yield ("press", False)
                w.cycle_repeat()
            else:
                for _ in range(3):
                    if (w.playback.get("repeat_state") or "off") == want:
                        break
                    yield ("press", False)
                    w.cycle_repeat()
            return self._playback_snapshot()

        raise ToolError(f"Unsupported playback action: {action}")


class McpSettingsDialog:
    @staticmethod
    def open(window, spm, runtime):
        dlg = spm.Dialog("AI control (MCP)", window, "Done")
        dlg.cancelButton.hide()
        dlg.widget.setMinimumWidth(540)
        dlg.text("Let AI models on this PC control Simple Playlist Manager with a live Bezier virtual mouse. "
                 "The server listens only on 127.0.0.1 and stores its secret token in Windows Credential Manager.")

        enable_switch = dlg.row("Enable MCP server", SwitchButton())
        enable_switch.setChecked(runtime.enabled())

        delete_switch = dlg.row("Allow deleting playlists", SwitchButton())
        delete_switch.setChecked(bool(window.store.get("mcp_allow_delete", False)))

        status_label = CaptionLabel()
        status_label.setWordWrap(True)
        dlg.viewLayout.addWidget(status_label)

        token_line = QHBoxLayout()
        token_line.setSpacing(8)
        token_box = LineEdit()
        token_box.setReadOnly(True)
        token_box.setEchoMode(QLineEdit.EchoMode.Password)
        token_box.setText(runtime.security.token())
        reveal_btn = PushButton("Show")
        copy_token_btn = PushButton("Copy token")
        rotate_btn = PushButton("New token")
        token_line.addWidget(token_box, 1)
        token_line.addWidget(reveal_btn)
        token_line.addWidget(copy_token_btn)
        token_line.addWidget(rotate_btn)
        dlg.viewLayout.addLayout(token_line)

        cfg_line = QHBoxLayout()
        cfg_line.setSpacing(8)
        stdio_btn = PushButton("Copy stdio config")
        http_btn = PushButton("Copy HTTP config")
        preview_btn = PushButton("Preview mouse")
        cfg_line.addWidget(stdio_btn)
        cfg_line.addWidget(http_btn)
        cfg_line.addStretch(1)
        cfg_line.addWidget(preview_btn)
        dlg.viewLayout.addLayout(cfg_line)

        hint = CaptionLabel("Press Esc at any time while the AI mouse is moving to stop it immediately.")
        hint.setWordWrap(True)
        dlg.viewLayout.addWidget(hint)

        def update_status():
            if runtime.server.running():
                status_label.setText(f"Active on {runtime.server.url()} (loopback only, 256-bit Bearer auth)")
            else:
                status_label.setText("MCP server is turned off.")

        def toggle_reveal():
            hidden = token_box.echoMode() == QLineEdit.EchoMode.Password
            token_box.setEchoMode(QLineEdit.EchoMode.Normal if hidden else QLineEdit.EchoMode.Password)
            reveal_btn.setText("Hide" if hidden else "Show")

        def on_enable_changed(checked):
            runtime.set_enabled(checked)
            update_status()

        def on_delete_changed(checked):
            window.store.set(mcp_allow_delete=bool(checked))

        def copy_note(text, message):
            QGuiApplication.clipboard().setText(text)
            InfoBar.success("", message, duration=2500, position=InfoBarPosition.TOP, parent=dlg)

        def rotate():
            fresh = runtime.security.rotate_token()
            token_box.setText(fresh)
            InfoBar.success("", "Generated a new MCP token and invalidated active AI sessions.",
                            duration=3200, position=InfoBarPosition.TOP, parent=dlg)

        enable_switch.checkedChanged.connect(on_enable_changed)
        delete_switch.checkedChanged.connect(on_delete_changed)
        reveal_btn.clicked.connect(toggle_reveal)
        copy_token_btn.clicked.connect(lambda: copy_note(runtime.security.token(), "Copied MCP Bearer token."))
        rotate_btn.clicked.connect(rotate)
        stdio_btn.clicked.connect(lambda: copy_note(runtime.stdio_config_json(), "Copied stdio MCP config JSON."))
        http_btn.clicked.connect(lambda: copy_note(runtime.http_config_json(), "Copied HTTP MCP config JSON."))
        preview_btn.clicked.connect(lambda: (dlg.accept(), runtime.controller.preview_mouse()))

        update_status()
        dlg.exec()


class McpRuntime(QObject):
    def __init__(self, window, spm):
        super().__init__(window)
        self.window = window
        self.spm = spm
        self.security = McpSecurity(spm.APP_NAME)
        self.controller = McpController(window, spm)
        self.server = McpServerHost(spm.APP_NAME, window.store, self.security, self.controller)
        self.server.client_connected.connect(self._on_client_connected)

        self.esc_shortcut = QShortcut(QKeySequence("Escape"), window)
        self.esc_shortcut.setContext(Qt.ShortcutContext.ApplicationShortcut)
        self.esc_shortcut.activated.connect(self.stop_if_busy)
        self.esc_shortcut.setEnabled(False)
        self.controller.choreo.status_changed.connect(self._on_status_changed)

        if self.enabled():
            try:
                self.server.start()
            except Exception as exc:
                InfoBar.warning("", f"MCP server could not start: {exc}", duration=5000,
                                position=InfoBarPosition.TOP, parent=window)

    def enabled(self):
        return self.window.store.get("mcp_enabled") is True

    def set_enabled(self, on):
        self.window.store.set(mcp_enabled=bool(on))
        if on:
            self.server.start()
        else:
            self.controller.choreo.cancel_all()
            self.server.stop()

    def shutdown(self):
        self.controller.choreo.cancel_all()
        self.controller.overlay.hide_immediately()
        self.server.stop()

    def busy(self):
        return self.controller.choreo.queue_size() > 0

    @Slot()
    def stop_if_busy(self):
        if self.busy():
            self.controller.choreo.cancel_all()
            InfoBar.info("", "Stopped AI mouse control.", duration=2500,
                         position=InfoBarPosition.BOTTOM, parent=self.window)

    @Slot(bool, str)
    def _on_status_changed(self, active, _label):
        self.esc_shortcut.setEnabled(bool(active))

    @Slot(str)
    def _on_client_connected(self, client_name):
        self.controller.overlay.greet(f"{client_name} connected")

    def open_settings(self):
        McpSettingsDialog.open(self.window, self.spm, self)

    def stdio_config_json(self):
        if getattr(sys, "frozen", False):
            cmd, args = sys.executable, ["--mcp"]
        else:
            cmd = sys.executable
            script = str(Path(self.spm.__file__).resolve())
            args = [script, "--mcp"]
        cfg = {"mcpServers": {"simple-playlist-manager": {"command": cmd, "args": args}}}
        return json.dumps(cfg, indent=2)

    def http_config_json(self):
        port = self.server.port or int(self.window.store.get("mcp_port") or MCP_DEFAULT_PORT)
        cfg = {
            "mcpServers": {
                "simple-playlist-manager": {
                    "url": f"http://127.0.0.1:{port}/mcp",
                    "headers": {"Authorization": f"Bearer {self.security.token()}"},
                }
            }
        }
        return json.dumps(cfg, indent=2)
