import base64
import csv
import ctypes
import hashlib
import html
import http.server
import itertools
import json
import math
import os
import queue
import re
import secrets
import socketserver
import sys
import threading
import time
import traceback
import urllib.parse
import webbrowser
from bisect import bisect_left
from collections import Counter, defaultdict
from datetime import datetime, timedelta, timezone
from pathlib import Path

if "--mcp" in sys.argv[1:]:
    sys.stdout = sys.stderr

import keyring
import requests
from keyring.errors import KeyringError
from PySide6.QtCore import (QAbstractListModel, QAbstractTableModel, QBuffer, QByteArray, QDate, QDateTime, QEvent,
                            QIODevice, QLocale, QMimeData, QModelIndex, QObject, QPoint, QPointF, QRect, QRectF, QSize,
                            QSortFilterProxyModel, QStandardPaths, Qt, QTimer, QUrl, Signal, Slot)
from PySide6.QtGui import (QColor, QDesktopServices, QDrag, QFont, QFontMetrics, QGuiApplication, QIcon, QIconEngine,
                           QImage, QImageReader, QKeySequence, QLinearGradient, QPainter, QPainterPath, QPalette, QPen,
                           QPixmap, QPixmapCache, QPolygonF, QShortcut)
from PySide6.QtNetwork import QLocalServer, QLocalSocket
from PySide6.QtWidgets import (QAbstractItemView, QApplication, QFileDialog, QGridLayout, QHBoxLayout, QHeaderView,
                               QListWidgetItem, QSizePolicy, QSplitter, QStackedWidget, QStyleOptionViewItem,
                               QVBoxLayout, QWidget)
from qfluentwidgets import (Action, BodyLabel, CaptionLabel, CheckBox, ComboBox, DropDownPushButton, FluentIcon,
                            FluentIconBase, FluentWidget, HorizontalSeparator, IconWidget, ImageLabel,
                            IndeterminateProgressRing, InfoBar, InfoBarIcon, InfoBarPosition, LineEdit,
                            ListItemDelegate, ListView, ListWidget, MenuAnimationType, MessageBox, MessageBoxBase,
                            PlainTextEdit, PrimaryPushButton, PrimaryToolButton, PushButton, RoundMenu, ScrollArea,
                            SearchLineEdit, SegmentedWidget, SimpleCardWidget, Slider, SpinBox, StateToolTip,
                            StrongBodyLabel, SubtitleLabel, SwitchButton, SystemThemeListener, TableItemDelegate,
                            TableView, Theme, TitleLabel, ToolTipFilter, TransparentPushButton,
                            TransparentToolButton, getFont, isDarkTheme, qconfig, setCustomStyleSheet, setTheme,
                            setThemeColor, themeColor)

import mcp_control

APP_NAME = "Simple Playlist Manager"
ICON = Path(__file__).resolve().parent / "assets" / "icon.ico"
API_BASE = "https://api.spotify.com/v1"
AUTH_URL = "https://accounts.spotify.com/authorize"
TOKEN_URL = "https://accounts.spotify.com/api/token"
DASHBOARD_URL = "https://developer.spotify.com/dashboard"
OPEN_URL = "https://open.spotify.com"
REDIRECT_PORT = 43819
REDIRECT_URI = f"http://127.0.0.1:{REDIRECT_PORT}/callback"
SCOPES = " ".join([
    "playlist-read-private", "playlist-read-collaborative", "playlist-modify-private", "playlist-modify-public",
    "ugc-image-upload", "user-library-read", "user-library-modify", "user-top-read", "user-read-recently-played",
    "user-read-playback-state", "user-modify-playback-state",
])
KEYRING_USER = "refresh_token"
LOGIN_TIMEOUT = 300
TIMEOUT = 20
MAX_RETRY_WAIT = 60
WORKERS = 4
PAGE = 50
ADD_BATCH = 100
LIBRARY_BATCH = 40
SEARCH_PAGE = 10
SEARCH_LIMIT = 1000
REPLACE_LIMIT = 100
MOVE_PROMPT = 100
UNDO_DEPTH = 20
COVER_LIMIT = 256 * 1024
COVER_SIZE = 640
THUMB = 24
SOURCE_THUMB = 32
ROW_HEIGHT = 34
HEADER_COVER = 56
DETAIL_ART = 64
PLAYER_ART = 48
PLAYER_HEIGHT = 84
PLAYER_CENTER = 560
PLAYER_POLL = 15000
PLAYER_IDLE_POLL = 30000
PLAYER_AWAY_POLL = 120000
PLAYER_QUOTA_POLL = 600000
PLACES_SHOWN = 12
CACHE_VERSION = 2
VERIFY_LIMIT = 200
SONG_MIME = "application/x-simple-playlist-manager-songs"
SAMPLE_TEXT = "The quick brown fox jumps over the lazy dog"
HINT_BUTTON = "PrimaryPushButton:disabled {{ color: rgba({0}, {1}); background-color: rgba({0}, 0.06); border: none; }}"
PLAY_BUTTON = "PrimaryToolButton { border-radius: 20px; }"
CLIENT_ID_PATTERN = re.compile(r"[0-9a-fA-F]{32}")
APP_DESCRIPTION = "Personal playlist manager"
FOLDERS_HELP = ("Folders have to be made in the Spotify app. Spotify doesn't share folders with other apps, so "
                "they don't show up here. The playlists inside them still do.")
COVER_FONTS = [("Bold", "Segoe UI", 900), ("Light", "Segoe UI", 300), ("Serif", "Georgia", 700),
               ("Poster", "Impact", 400), ("Handwritten", "Segoe Print", 700), ("Typewriter", "Consolas", 700)]
COVER_COLORS = ["#1c1c1e", "#f4f1ea", "#d1495b", "#edae49", "#00798c", "#30638e", "#003d5b", "#6a994e",
                "#bc4b51", "#8d6a9f"]
COVER_GRADIENTS = [("#ff7e5f", "#feb47b"), ("#2193b0", "#6dd5ed"), ("#134e5e", "#71b280"), ("#355c7d", "#c06c84"),
                   ("#f7971e", "#ffd200"), ("#0f2027", "#2c5364"), ("#ee9ca7", "#ffdde1"), ("#cb2d3e", "#ef473a")]
COVER_INKS = ["#ffffff", "#1c1c1e", "#f4f1ea", "#edae49", "#d1495b", "#6dd5ed"]
COVER_SHAPES = ["None", "Circle", "Ring", "Arch", "Stripes", "Dots", "Waves", "Frame"]
COVER_TEMPLATES = [
    {"background": ("solid", ("#d1495b",)), "font": 3, "size": 120, "color": "#ffffff", "valign": "bottom",
     "align": "left", "shape": "None"},
    {"background": ("gradient", COVER_GRADIENTS[0]), "font": 0, "size": 96, "color": "#ffffff", "valign": "bottom",
     "align": "left", "shape": "Circle"},
    {"background": ("solid", ("#f4f1ea",)), "font": 1, "size": 72, "color": "#1c1c1e", "valign": "middle",
     "align": "center", "shape": "Frame"},
    {"background": ("gradient", COVER_GRADIENTS[5]), "font": 2, "size": 84, "color": "#ffffff", "valign": "bottom",
     "align": "left", "shape": "Dots"},
    {"background": ("gradient", COVER_GRADIENTS[1]), "font": 0, "size": 88, "color": "#ffffff", "valign": "bottom",
     "align": "center", "shape": "Waves"},
    {"background": ("solid", ("#edae49",)), "font": 4, "size": 80, "color": "#1c1c1e", "valign": "top",
     "align": "left", "shape": "Stripes"},
    {"background": ("solid", ("#003d5b",)), "font": 5, "size": 72, "color": "#edae49", "valign": "top",
     "align": "right", "shape": "Arch"},
    {"background": ("solid", ("#1c1c1e",)), "font": 0, "size": 100, "color": "#ffffff", "valign": "bottom",
     "align": "left", "shape": "Ring"},
]
COVER_ALIGN = {"left": Qt.AlignmentFlag.AlignLeft, "center": Qt.AlignmentFlag.AlignHCenter,
               "right": Qt.AlignmentFlag.AlignRight}
COVER_VALIGN = {"top": Qt.AlignmentFlag.AlignTop, "middle": Qt.AlignmentFlag.AlignVCenter,
                "bottom": Qt.AlignmentFlag.AlignBottom}
ITEM_FIELDS = ("total,items(added_at,added_by(id),item(uri,name,duration_ms,explicit,track_number,disc_number,"
               "external_ids(isrc),artists(name),album(id,name,album_type,total_tracks,release_date,images)))")
PLAYLIST_FIELDS = "id,name,description,public,collaborative,snapshot_id,images,owner(id,display_name),items(total)"
LIKED, TOP, RECENT = "liked", "top", "recent"
LIBRARY_NAMES = {LIKED: "Liked Songs", TOP: "Top tracks", RECENT: "Recently played"}
LIBRARY_ICONS = {LIKED: FluentIcon.HEART, TOP: FluentIcon.MUSIC, RECENT: FluentIcon.HISTORY}
TOP_RANGES = [("short_term", "Last 4 weeks"), ("medium_term", "Last 6 months"), ("long_term", "All time")]
SORT_FIELDS = ["Title", "Artist", "Album", "Date added", "Length", "Release date"]
SORT_KEYS = {
    "Title": lambda s: s["name"].casefold(),
    "Artist": lambda s: (", ".join(s["artists"]).casefold(), s["album"].casefold()),
    "Album": lambda s: s["album"].casefold(),
    "Date added": lambda s: s["added_at"],
    "Length": lambda s: s["duration_ms"],
    "Release date": lambda s: s["release_date"],
}
CSV_COLUMNS = ["position", "title", "artists", "album", "release_date", "duration_ms", "added_at", "uri", "isrc"]
ROLE = Qt.ItemDataRole
KIND_ROLE = ROLE.UserRole + 1
PAINT_ROLE = ROLE.UserRole + 2

MSG_FORBIDDEN = ("Spotify refused the request. In your developer app, open User Management and make sure your "
                 "own Spotify account email is listed.")
MSG_QUOTA = "Spotify's daily limit for developer apps is used up. Try again later."
MSG_NO_DEVICE = "Open Spotify on any device, then try again."
MSG_PREMIUM = "Playing songs needs Spotify Premium."
MSG_PLAYER_REFUSED = "Spotify didn't allow that on the current device right now."
MSG_OFFLINE = "Can't reach Spotify. Check your internet connection."
MSG_OFFLINE_BANNER = ("You're offline. Your saved library is still here, and editing is off until the "
                      "connection is back.")
MSG_PORT = f"Another program is using port {REDIRECT_PORT}. Close it and try again."
MSG_EXPIRED = "Your Spotify login has expired. Connect again."
MSG_LOGIN_REJECTED = "Spotify didn't accept the login. Check the Client ID and the redirect URI, then try again."
MSG_CHANGED = "This playlist changed in Spotify, so it was reloaded. Try again."
MSG_VIEW_ONLY = ("Spotify only shares the songs of playlists you own or collaborate on. "
                 "Open it in Spotify to see them.")
MSG_WAIT = "Wait a moment for the playlist to finish loading."
SEARCH_HINT = "Search Spotify, then press + or drag songs into the open playlist or onto one on the left."
CALLBACK_PAGE = (b"<!doctype html><meta charset=utf-8><title>Simple Playlist Manager</title>"
                 b"<p style=\"font:16px Segoe UI,sans-serif;margin:40px\">You can close this tab.</p>")
NOISE = r"feat\.?|ft\.?|featuring|remaster(?:ed)?|version|radio edit"


def chunks(items, size):
    items = list(items)
    return [items[i:i + size] for i in range(0, len(items), size)]


def runs(entries):
    result = []
    for index, uri in entries:
        if result and result[-1][0] + len(result[-1][1]) == index:
            result[-1][1].append(uri)
        else:
            result.append((index, [uri]))
    return result


def plural(count, word):
    return f"{count} {word}{'' if count == 1 else 's'}"


def now_stamp():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def replace_safe(uris):
    return all(uri and not uri.startswith("spotify:local:") for uri in uris)


def replaceable(uris):
    return len(uris) <= REPLACE_LIMIT and replace_safe(uris)


def addable(song):
    return bool(song) and song["uri"].startswith("spotify:") and not song["uri"].startswith("spotify:local:")


def normalize(text):
    text = (text or "").casefold()
    text = re.sub(rf"\s*[\(\[][^\)\]]*\b(?:{NOISE})[^\)\]]*[\)\]]", "", text)
    text = re.sub(rf"\s+-\s+[^-]*\b(?:{NOISE})[^-]*$", "", text)
    text = re.sub(r"\s+(?:feat\.?|ft\.?|featuring)\s.*$", "", text)
    text = re.sub(r"['’`]", "", text)
    text = re.sub(r"[^\w\s]", " ", text)
    return " ".join(text.split())


def primary_artist(song):
    return normalize(song["artists"][0]) if song.get("artists") else ""


def parse_line(line):
    line = re.sub(r"^\s*\d+[.)]\s+", "", line or "").strip()
    if not line:
        return None
    parts = re.split("\\s[-\\u2013]\\s", line, maxsplit=1)
    if len(parts) == 2 and parts[0].strip() and parts[1].strip():
        return parts[0].strip(), parts[1].strip()
    return "", line


def search_queries(artist, title):
    if artist:
        return [f'track:"{title}" artist:"{artist}"', f"{artist} {title}"]
    return [title]


def is_sure(artist, title, song):
    if not artist or normalize(song["name"]) != normalize(title):
        return False
    names = song["artists"]
    return normalize(artist) in {primary_artist(song), normalize(", ".join(names))}


def format_length(ms):
    seconds = round((ms or 0) / 1000)
    return f"{seconds // 60}:{seconds % 60:02d}"


def format_total(ms):
    hours, minutes = divmod(round(ms / 60000), 60)
    return f"{hours} hr {minutes} min" if hours else f"{minutes} min"


def parse_time(stamp):
    try:
        return datetime.fromisoformat(stamp.replace("Z", "+00:00"))
    except (AttributeError, ValueError):
        return None


def format_added(stamp, now=None):
    when = parse_time(stamp)
    if not when or when.year < 2000:
        return ""
    delta = (now or datetime.now(timezone.utc)) - when
    if delta < timedelta(minutes=1):
        return "Just now"
    if delta < timedelta(hours=1):
        return f"{delta.seconds // 60} min ago"
    if delta < timedelta(days=1):
        return f"{delta.seconds // 3600} hr ago"
    if delta < timedelta(days=7):
        return f"{plural(delta.days, 'day')} ago"
    local = when.astimezone()
    return QLocale().toString(QDate(local.year, local.month, local.day), QLocale.FormatType.ShortFormat)


def longest_increasing(values):
    tails, tail_index, previous = [], [], [-1] * len(values)
    for i, value in enumerate(values):
        k = bisect_left(tails, value)
        if k == len(tails):
            tails.append(value)
            tail_index.append(i)
        else:
            tails[k] = value
            tail_index[k] = i
        previous[i] = tail_index[k - 1] if k else -1
    result, i = [], tail_index[-1] if tail_index else -1
    while i >= 0:
        result.append(i)
        i = previous[i]
    return result[::-1]


def apply_move(order, start, before, length):
    block = order[start:start + length]
    del order[start:start + length]
    at = before if before <= start else before - length
    order[at:at] = block


def plan_moves(order):
    n = len(order)
    position = [0] * n
    for target, index in enumerate(order):
        position[index] = target
    keep = set(longest_increasing(position))
    current = list(range(n))
    moves = []
    t = 0
    while t < n:
        if order[t] in keep:
            t += 1
            continue
        start = current.index(order[t])
        length = 1
        while (t + length < n and order[t + length] not in keep and start + length < n
               and current[start + length] == order[t + length]):
            length += 1
        before = current.index(order[t - 1]) + 1 if t else 0
        if before != start:
            moves.append((start, before, length))
            apply_move(current, start, before, length)
        t += length
    return moves


def duplicate_groups(songs):
    parent = list(range(len(songs)))

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    seen = {}
    for i, song in enumerate(songs):
        if not song or not song["uri"]:
            continue
        keys = [("uri", song["uri"])]
        if song.get("isrc"):
            keys.append(("isrc", song["isrc"].upper()))
        title = normalize(song["name"])
        if title:
            keys.append(("name", title, primary_artist(song)))
        for key in keys:
            if key in seen:
                parent[root(i)] = root(seen[key])
            else:
                seen[key] = i
    groups = defaultdict(list)
    for i, song in enumerate(songs):
        if song and song["uri"]:
            groups[root(i)].append(i)
    found = [sorted(g, key=lambda i: (songs[i]["added_at"] or "9", i)) for g in groups.values() if len(g) > 1]
    return sorted(found, key=min)


def cover_jpeg(image):
    side = min(image.width(), image.height())
    if side < 1:
        raise ValueError("That file isn't an image that can be used as a cover.")
    square = image.copy((image.width() - side) // 2, (image.height() - side) // 2, side, side)
    canvas = QImage(COVER_SIZE, COVER_SIZE, QImage.Format.Format_RGB32)
    canvas.fill(QColor(255, 255, 255))
    painter = QPainter(canvas)
    painter.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
    painter.drawImage(QRect(0, 0, COVER_SIZE, COVER_SIZE), square)
    painter.end()
    for quality in range(90, 4, -5):
        buffer = QBuffer()
        buffer.open(QIODevice.OpenModeFlag.WriteOnly)
        canvas.save(buffer, "JPEG", quality)
        data = base64.b64encode(bytes(buffer.data()))
        if len(data) < COVER_LIMIT:
            return data
    raise ValueError("That image is too detailed to fit Spotify's 256 KB cover limit.")


def safe_filename(name):
    safe = re.sub(r'[\\/:*?"<>|\x00-\x1f]', "_", name).strip().rstrip(". ") or "playlist"
    if safe.split(".")[0].upper() in {"CON", "PRN", "AUX", "NUL", *(f"COM{n}" for n in range(1, 10)),
                                      *(f"LPT{n}" for n in range(1, 10))}:
        safe = "_" + safe
    return safe[:120]


def quoted_names(playlists):
    if len(playlists) > 3:
        return plural(len(playlists), "playlist")
    quoted = [f"\"{playlist['name']}\"" for playlist in playlists]
    return quoted[0] if len(quoted) == 1 else ", ".join(quoted[:-1]) + " and " + quoted[-1]


def write_csv(path, songs):
    with open(path, "w", newline="", encoding="utf-8-sig") as file:
        writer = csv.writer(file)
        writer.writerow(CSV_COLUMNS)
        for position, song in enumerate(songs, 1):
            writer.writerow([position, song["name"], ", ".join(song["artists"]), song["album"],
                             song["release_date"], song["duration_ms"], song["added_at"], song["uri"], song["isrc"]])


def read_csv(path):
    with open(path, newline="", encoding="utf-8-sig") as file:
        rows = list(csv.DictReader(file))
    entries = []
    for row in rows:
        uri = (row.get("uri") or "").strip()
        title = (row.get("title") or "").strip()
        if uri.startswith("spotify:track:"):
            entries.append(uri)
        elif title:
            entries.append(((row.get("artists") or "").split(",")[0].strip(), title))
    return entries


def pick_image(images, pixels):
    if not images:
        return None
    fitting = [image for image in images if image[0] >= pixels]
    return (min(fitting) if fitting else max(images))[1]


def song_from_item(entry):
    wrapped = "added_at" in entry or "played_at" in entry or "item" in entry
    track = entry.get("item", entry.get("track")) if wrapped else entry
    if not isinstance(track, dict):
        track = {}
    album = track.get("album") or {}
    return {
        "uri": track.get("uri") or "",
        "name": track.get("name") or "Unavailable song",
        "artists": [artist["name"] for artist in track.get("artists") or [] if artist and artist.get("name")],
        "album": album.get("name") or "",
        "release_date": album.get("release_date") or "",
        "duration_ms": track.get("duration_ms") or 0,
        "isrc": (track.get("external_ids") or {}).get("isrc") or "",
        "images": sorted([image.get("width") or 0, image["url"]] for image in album.get("images") or []
                         if image and image.get("url")),
        "added_at": entry.get("added_at") or entry.get("played_at") or "",
        "added_by": ((entry.get("added_by") or {}).get("id") or "") if wrapped else "",
        "explicit": bool(track.get("explicit")),
        "track_number": track.get("track_number") or 0,
        "disc_number": track.get("disc_number") or 0,
        "album_id": album.get("id") or "",
        "album_type": album.get("album_type") or "",
        "total_tracks": album.get("total_tracks") or 0,
    }


def playlist_from_api(data):
    owner = data.get("owner") or {}
    return {
        "id": data["id"],
        "name": data.get("name") or "",
        "description": html.unescape(data.get("description") or "").strip(),
        "public": bool(data.get("public")),
        "collaborative": bool(data.get("collaborative")),
        "snapshot_id": data.get("snapshot_id") or "",
        "owner_id": owner.get("id") or "",
        "owner_name": owner.get("display_name") or owner.get("id") or "",
        "total": (data.get("items") or data.get("tracks") or {}).get("total") or 0,
        "images": sorted([image.get("width") or 0, image["url"]] for image in data.get("images") or []
                         if image and image.get("url")),
    }


def song_mime(origin, rows, songs):
    mime = QMimeData()
    mime.setData(SONG_MIME, QByteArray(json.dumps({"origin": origin, "rows": rows, "songs": songs}).encode()))
    mime.setText("\n".join(filter(None, (song_link(song) for song in songs))))
    return mime


def drag_card(songs, cover, ratio):
    dark = isDarkTheme()
    title = songs[0].get("name") or "Unknown song"
    if len(songs) == 1:
        caption = ", ".join(songs[0].get("artists") or [])
    else:
        caption = f"and {plural(len(songs) - 1, 'more song')}"
    room = max(QFontMetrics(getFont(13)).horizontalAdvance(title), QFontMetrics(getFont(11)).horizontalAdvance(caption))
    text_width = min(max(room, 100), 220)
    stack = 5 if len(songs) > 1 else 0
    card = QRectF(20, 14, 62 + text_width, 48)
    pixmap = QPixmap(round((card.right() + stack + 8) * ratio), round((card.bottom() + stack + 8) * ratio))
    pixmap.setDevicePixelRatio(ratio)
    pixmap.fill(Qt.GlobalColor.transparent)
    painter = QPainter(pixmap)
    painter.setRenderHints(QPainter.RenderHint.Antialiasing | QPainter.RenderHint.SmoothPixmapTransform)
    fill = QColor(44, 44, 44) if dark else QColor(252, 252, 252)
    edge = QColor(255, 255, 255, 28) if dark else QColor(0, 0, 0, 30)
    for rect in ([card.translated(stack, stack)] if stack else []) + [card]:
        painter.setPen(Qt.PenStyle.NoPen)
        for spread, alpha in ((4, 8), (2, 16)):
            painter.setBrush(QColor(0, 0, 0, alpha * (3 if dark else 1)))
            painter.drawRoundedRect(rect.adjusted(-spread, 2 - spread, spread, 2 + spread), 6 + spread, 6 + spread)
        painter.setPen(QPen(edge, 1))
        painter.setBrush(fill)
        painter.drawRoundedRect(rect.adjusted(0.5, 0.5, -0.5, -0.5), 6, 6)
    painter.drawPixmap(QRectF(card.left() + 8, card.top() + 8, 32, 32), cover, QRectF(cover.rect()))
    draw_lines(painter, QRect(round(card.left()) + 50, round(card.top()) + 6, text_width, 36), title, caption)
    painter.end()
    return pixmap


def start_song_drag(view, actions, art):
    indexes = [index for index in view.selectionModel().selectedIndexes()
               if index.flags() & Qt.ItemFlag.ItemIsDragEnabled]
    data = view.model().mimeData(indexes) if indexes else None
    if data is None or not data.hasFormat(SONG_MIME):
        return
    songs = json.loads(bytes(data.data(SONG_MIME)).decode())["songs"]
    if not songs:
        return
    images = songs[0].get("images") or []
    cover = art.pixmap(images, SOURCE_THUMB, 4) or art.pixmap(images, THUMB, 4) or art.empty(SOURCE_THUMB, 4)
    drag = QDrag(view)
    drag.setMimeData(data)
    drag.setPixmap(drag_card(songs, cover, view.devicePixelRatioF()))
    drag.setHotSpot(QPoint(0, 0))
    default = view.defaultDropAction()
    drag.exec(actions, default if default & actions else Qt.DropAction.CopyAction)


def format_release(date):
    parts = (date or "").split("-")
    try:
        numbers = [int(part) for part in parts]
    except ValueError:
        return date or ""
    if len(numbers) == 3 and QDate(*numbers).isValid():
        return QDate(*numbers).toString("MMMM d, yyyy")
    if len(numbers) == 2 and 1 <= numbers[1] <= 12:
        return QDate(numbers[0], numbers[1], 1).toString("MMMM yyyy")
    return date


def format_when(stamp, time_too=True):
    when = parse_time(stamp)
    if not when or when.year < 2000:
        return ""
    local = QDateTime.fromSecsSinceEpoch(int(when.timestamp()))
    kind = QLocale.FormatType.ShortFormat
    return QLocale().toString(local, kind) if time_too else QLocale().toString(local.date(), kind)


def album_label(data):
    rights = data.get("copyrights") or []
    line = next((c.get("text") for c in rights if c.get("type") == "P"), None) or next(
        (c.get("text") for c in rights), "")
    return re.sub(r"^\s*(?:(?:℗|©|\([PCpc]\))\s*)*(?:\d{4}\s*)?", "", line or "").strip()


def song_link(song):
    parts = song["uri"].split(":")
    return f"{OPEN_URL}/{parts[1]}/{parts[2]}" if len(parts) == 3 else ""


def text_color(secondary=False):
    color = QColor(255, 255, 255) if isDarkTheme() else QColor(0, 0, 0)
    if secondary:
        color.setAlpha(155 if isDarkTheme() else 140)
    return color


def placeholder_color():
    return QColor(255, 255, 255, 24) if isDarkTheme() else QColor(0, 0, 0, 18)


def draw_bar(painter, rect, radius=4):
    painter.setPen(Qt.PenStyle.NoPen)
    painter.setBrush(placeholder_color())
    painter.drawRoundedRect(QRectF(rect), radius, radius)


def draw_lines(painter, rect, title, caption):
    painter.setFont(getFont(13))
    painter.setPen(text_color())
    metrics = painter.fontMetrics()
    top = QRect(rect.left(), rect.top(), rect.width(), rect.height() // 2)
    painter.drawText(top, Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignBottom,
                     metrics.elidedText(title, Qt.TextElideMode.ElideRight, rect.width()))
    painter.setFont(getFont(11))
    painter.setPen(text_color(True))
    bottom = QRect(rect.left(), rect.center().y() + 3, rect.width(), rect.height() // 2)
    painter.drawText(bottom, Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignTop,
                     painter.fontMetrics().elidedText(caption, Qt.TextElideMode.ElideRight, rect.width()))


def collect(fetch):
    songs, offset = [], 0
    while True:
        page = fetch(offset)
        items = page.get("items") or []
        songs += [song_from_item(item) for item in items]
        offset += len(items)
        if not items or offset >= page.get("total", 0):
            return songs


class ApiError(Exception):
    def __init__(self, message, status=0, reason=""):
        super().__init__(message)
        self.status = status
        self.reason = reason


def replace_file(src, dst, attempts=12):
    for attempt in range(attempts):
        try:
            os.replace(src, dst)
            return
        except PermissionError:
            if attempt == attempts - 1:
                raise
        except OSError as error:
            if getattr(error, "winerror", 0) not in (5, 32) or attempt == attempts - 1:
                raise
        time.sleep(0.02 * (attempt + 1))


class Store:
    def __init__(self, root=None):
        self.root = Path(root or QStandardPaths.writableLocation(QStandardPaths.StandardLocation.AppDataLocation))
        self.art_dir = self.root / "art"
        self.cache_dir = self.root / "cache"
        for folder in (self.art_dir, self.cache_dir):
            folder.mkdir(parents=True, exist_ok=True)
        self.lock = threading.RLock()
        self.settings_path = self.root / "settings.json"
        self.settings = self._load(self.settings_path)

    def _load(self, path):
        with self.lock:
            for attempt in range(6):
                try:
                    data = json.loads(path.read_text("utf-8"))
                    break
                except PermissionError:
                    if attempt == 5:
                        return {}
                    time.sleep(0.02 * (attempt + 1))
                except (OSError, ValueError):
                    return {}
            return data if isinstance(data, dict) else {}

    def _dump(self, path, data):
        with self.lock:
            tmp = path.with_name(f"{path.name}.{os.getpid()}.{threading.get_ident()}.{secrets.token_hex(4)}.tmp")
            try:
                tmp.write_text(json.dumps(data, ensure_ascii=False), "utf-8")
                replace_file(tmp, path)
            except BaseException:
                tmp.unlink(missing_ok=True)
                raise

    def get(self, key, default=None):
        with self.lock:
            return self.settings.get(key, default)

    def set(self, **values):
        with self.lock:
            self.settings.update(values)
            self._dump(self.settings_path, self.settings)

    def cache(self, name):
        return self._load(self.cache_dir / f"{name}.json")

    def save_cache(self, name, data):
        self._dump(self.cache_dir / f"{name}.json", data)

    def clear_cache(self):
        with self.lock:
            for folder in (self.cache_dir, self.art_dir):
                for file in folder.iterdir():
                    try:
                        file.unlink(missing_ok=True)
                    except OSError:
                        pass


class CallbackHandler(http.server.BaseHTTPRequestHandler):
    timeout = 5

    def do_GET(self):
        url = urllib.parse.urlsplit(self.path)
        if url.path != "/callback":
            self.send_error(404)
            return
        self.server.result = dict(urllib.parse.parse_qsl(url.query))
        self.send_response(200)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(CALLBACK_PAGE)))
        self.end_headers()
        self.wfile.write(CALLBACK_PAGE)

    def log_message(self, *args):
        pass


class CallbackServer(socketserver.TCPServer):
    allow_reuse_address = False
    timeout = 0.5

    def __init__(self):
        super().__init__(("127.0.0.1", REDIRECT_PORT), CallbackHandler)
        self.result = {}


class Auth:
    def __init__(self, store):
        self.store = store
        self.lock = threading.Lock()
        self.cancelled = threading.Event()
        self.access_token = None
        self.expires_at = 0.0

    def refresh_token(self):
        try:
            return keyring.get_password(APP_NAME, KEYRING_USER)
        except KeyringError:
            return None

    def connected(self):
        return bool(self.store.get("client_id") and self.refresh_token())

    def _request_token(self, data, rejected_message):
        try:
            r = requests.post(TOKEN_URL, data=data, timeout=TIMEOUT)
        except requests.RequestException as e:
            raise ApiError(MSG_OFFLINE, reason="OFFLINE") from e
        if r.status_code in (400, 401):
            raise ApiError(rejected_message, r.status_code, "AUTH")
        if not r.ok:
            raise ApiError(f"Spotify login failed ({r.status_code}). Try again.", r.status_code)
        body = r.json()
        self.access_token = body["access_token"]
        self.expires_at = time.time() + body.get("expires_in", 3600) - 60
        if body.get("refresh_token"):
            keyring.set_password(APP_NAME, KEYRING_USER, body["refresh_token"])

    def token(self):
        with self.lock:
            if not self.access_token or time.time() >= self.expires_at:
                refresh, client_id = self.refresh_token(), self.store.get("client_id")
                if not refresh or not client_id:
                    raise ApiError(MSG_EXPIRED, 401, "AUTH")
                self._request_token({"grant_type": "refresh_token", "refresh_token": refresh,
                                     "client_id": client_id}, MSG_EXPIRED)
            return self.access_token

    def invalidate(self, token):
        with self.lock:
            if self.access_token == token:
                self.access_token = None

    def login(self, client_id):
        self.cancelled.clear()
        verifier = secrets.token_urlsafe(48)
        challenge = base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).rstrip(b"=").decode()
        state = secrets.token_urlsafe(16)
        try:
            server = CallbackServer()
        except OSError as e:
            raise ApiError(MSG_PORT, reason="PORT") from e
        query = urllib.parse.urlencode({
            "client_id": client_id, "response_type": "code", "redirect_uri": REDIRECT_URI,
            "code_challenge_method": "S256", "code_challenge": challenge, "scope": SCOPES, "state": state,
        })
        deadline = time.monotonic() + LOGIN_TIMEOUT
        with server:
            webbrowser.open(f"{AUTH_URL}?{query}")
            while not server.result:
                if self.cancelled.is_set():
                    raise ApiError("Connecting was cancelled.", reason="CANCELLED")
                if time.monotonic() > deadline:
                    raise ApiError("The browser step took too long. Press Connect to try again.", reason="TIMEOUT")
                server.handle_request()
            result = server.result
        if result.get("state") != state:
            raise ApiError("The reply from Spotify didn't match. Press Connect to try again.")
        if result.get("error") == "access_denied":
            raise ApiError("Access was declined in the browser. Press Connect to try again.")
        if "error" in result or "code" not in result:
            raise ApiError(f"Spotify returned an error: {result.get('error', 'no code')}.")
        with self.lock:
            self._request_token({"grant_type": "authorization_code", "code": result["code"],
                                 "redirect_uri": REDIRECT_URI, "client_id": client_id,
                                 "code_verifier": verifier}, MSG_LOGIN_REJECTED)
        self.store.set(client_id=client_id)

    def cancel_login(self):
        self.cancelled.set()

    def check_client(self, client_id):
        try:
            r = requests.post(TOKEN_URL, data={"grant_type": "authorization_code", "code": "check",
                                               "redirect_uri": REDIRECT_URI, "client_id": client_id,
                                               "code_verifier": "c" * 43}, timeout=TIMEOUT)
            error = r.json().get("error")
        except (requests.RequestException, ValueError, AttributeError):
            return None
        return {"invalid_client": False, "invalid_grant": True}.get(error)

    def sign_out(self):
        with self.lock:
            self.access_token = None
            try:
                keyring.delete_password(APP_NAME, KEYRING_USER)
            except KeyringError:
                pass


class Api:
    def __init__(self, auth):
        self.auth = auth
        self.local = threading.local()
        self.on_wait = None

    def connected(self):
        return self.auth.connected()

    def login(self, client_id):
        self.auth.login(client_id)

    def cancel_login(self):
        self.auth.cancel_login()

    def check_client(self, client_id):
        return self.auth.check_client(client_id)

    def sign_out(self):
        self.auth.sign_out()

    def _session(self):
        if not hasattr(self.local, "session"):
            self.local.session = requests.Session()
        return self.local.session

    def call(self, method, path, params=None, body=None, data=None, headers=None):
        url = path if path.startswith("https://") else API_BASE + path
        refreshed = False
        while True:
            token = self.auth.token()
            try:
                r = self._session().request(method, url, params=params, json=body, data=data, timeout=TIMEOUT,
                                            headers={"Authorization": f"Bearer {token}", **(headers or {})})
            except requests.RequestException as e:
                raise ApiError(MSG_OFFLINE, reason="OFFLINE") from e
            if r.status_code == 401 and not refreshed:
                self.auth.invalidate(token)
                refreshed = True
                continue
            if r.status_code == 429 and self._details(r)[0] != "QUOTA_EXCEEDED":
                try:
                    wait = float(r.headers.get("Retry-After", 5))
                except ValueError:
                    wait = 5.0
                if wait > MAX_RETRY_WAIT:
                    raise ApiError(f"Spotify asked to wait {round(wait / 60)} minutes. Try again later.", 429,
                                   "RATE_LIMITED")
                if wait > 3 and self.on_wait:
                    self.on_wait(wait)
                time.sleep(wait)
                continue
            if r.status_code >= 400:
                raise self._error(r)
            if not r.content:
                return {}
            try:
                return r.json()
            except ValueError:
                return {}

    @staticmethod
    def _details(r):
        try:
            error = r.json().get("error")
        except (ValueError, AttributeError):
            return "", ""
        if isinstance(error, dict):
            return error.get("reason", ""), error.get("message", "")
        return "", str(error or "")

    def _error(self, r):
        reason, message = self._details(r)
        if r.status_code == 401:
            return ApiError(MSG_EXPIRED, 401, "AUTH")
        if reason == "QUOTA_EXCEEDED":
            return ApiError(MSG_QUOTA, r.status_code, reason)
        if reason == "NO_ACTIVE_DEVICE":
            return ApiError(MSG_NO_DEVICE, r.status_code, reason)
        if reason == "PREMIUM_REQUIRED":
            return ApiError(MSG_PREMIUM, r.status_code, reason)
        if r.status_code == 403 and message.startswith("Player command failed"):
            return ApiError(MSG_PLAYER_REFUSED, 403, reason)
        if r.status_code == 403:
            return ApiError(MSG_FORBIDDEN, 403, reason)
        return ApiError(message or f"Spotify returned an error ({r.status_code}).", r.status_code, reason)

    def image(self, url):
        r = self._session().get(url, timeout=TIMEOUT)
        r.raise_for_status()
        return r.content

    def page(self, path, offset=0, limit=PAGE, **params):
        return self.call("GET", path, params={**params, "limit": limit, "offset": offset})

    def me(self):
        return self.call("GET", "/me")

    def playlists(self, offset=0):
        return self.page("/me/playlists", offset)

    def playlist(self, pid):
        return self.call("GET", f"/playlists/{pid}", params={"fields": PLAYLIST_FIELDS})

    def album(self, album_id):
        return self.call("GET", f"/albums/{album_id}")

    def state(self, pid):
        data = self.call("GET", f"/playlists/{pid}", params={"fields": "snapshot_id,items(total)"})
        return data["snapshot_id"], (data.get("items") or {}).get("total", 0)

    def items(self, pid, offset=0):
        return self.page(f"/playlists/{pid}/items", offset, fields=ITEM_FIELDS)

    def all_uris(self, pid):
        uris, offset = [], 0
        while True:
            page = self.page(f"/playlists/{pid}/items", offset, fields="total,items(item(uri))")
            items = page.get("items") or []
            uris += [(item.get("item") or {}).get("uri") or "" for item in items]
            offset += len(items)
            if not items or offset >= page.get("total", 0):
                return uris

    def liked(self, offset=0):
        return self.page("/me/tracks", offset)

    def top(self, time_range, offset=0):
        return self.page("/me/top/tracks", offset, time_range=time_range)

    def recent(self, offset=0):
        return self.call("GET", "/me/player/recently-played", params={"limit": PAGE}) if not offset else {"items": []}

    def search(self, query, offset=0, limit=SEARCH_PAGE):
        return self.call("GET", "/search", params={"q": query, "type": "track", "limit": limit, "offset": offset})

    def add(self, pid, uris, position=None):
        snapshot = None
        for batch in chunks(uris, ADD_BATCH):
            body = {"uris": batch}
            if position is not None:
                body["position"] = position
                position += len(batch)
            snapshot = self.call("POST", f"/playlists/{pid}/items", body=body).get("snapshot_id")
        return snapshot

    def remove(self, pid, uris):
        snapshot = None
        for batch in chunks(dict.fromkeys(uris), ADD_BATCH):
            snapshot = self.call("DELETE", f"/playlists/{pid}/items",
                                 body={"items": [{"uri": uri} for uri in batch]}).get("snapshot_id")
        return snapshot

    def move(self, pid, start, before, length):
        body = {"range_start": start, "insert_before": before, "range_length": length}
        return self.call("PUT", f"/playlists/{pid}/items", body=body).get("snapshot_id")

    def replace(self, pid, uris):
        snapshot = self.call("PUT", f"/playlists/{pid}/items", body={"uris": uris[:ADD_BATCH]}).get("snapshot_id")
        return self.add(pid, uris[ADD_BATCH:]) or snapshot

    def create(self, name, description="", public=False):
        return self.call("POST", "/me/playlists", body={"name": name, "description": description, "public": public})

    def edit(self, pid, details):
        self.call("PUT", f"/playlists/{pid}", body=details)

    def upload_cover(self, pid, data):
        self.call("PUT", f"/playlists/{pid}/images", data=data, headers={"Content-Type": "image/jpeg"})

    def unfollow(self, pid):
        self.call("DELETE", "/me/library", params={"uris": f"spotify:playlist:{pid}"})

    def follow(self, pid):
        self.call("PUT", "/me/library", params={"uris": f"spotify:playlist:{pid}"})

    def set_liked(self, uris, liked):
        for batch in chunks(uris, LIBRARY_BATCH):
            self.call("PUT" if liked else "DELETE", "/me/library", params={"uris": ",".join(batch)})

    def liked_status(self, uris):
        result = []
        for batch in chunks(uris, LIBRARY_BATCH):
            result += self.call("GET", "/me/library/contains", params={"uris": ",".join(batch)})
        return result

    def play(self, body=None):
        try:
            self.call("PUT", "/me/player/play", body=body)
        except ApiError as error:
            if error.reason != "NO_ACTIVE_DEVICE":
                raise
            ready = [device for device in self.devices() if device.get("id") and not device.get("is_restricted")]
            if not ready:
                raise
            self.call("PUT", "/me/player/play", params={"device_id": ready[0]["id"]}, body=body)

    def queue(self, uri):
        self.call("POST", "/me/player/queue", params={"uri": uri})

    def playback(self):
        return self.call("GET", "/me/player", params={"additional_types": "episode"})

    def devices(self):
        return self.call("GET", "/me/player/devices").get("devices") or []

    def resume(self):
        self.play()

    def pause(self):
        self.call("PUT", "/me/player/pause")

    def skip(self, forward):
        self.call("POST", f"/me/player/{'next' if forward else 'previous'}")

    def seek(self, position):
        self.call("PUT", "/me/player/seek", params={"position_ms": int(position)})

    def shuffle(self, on):
        self.call("PUT", "/me/player/shuffle", params={"state": "true" if on else "false"})

    def repeat(self, mode):
        self.call("PUT", "/me/player/repeat", params={"state": mode})

    def volume(self, percent):
        self.call("PUT", "/me/player/volume", params={"volume_percent": int(percent)})

    def transfer(self, device_id, play):
        self.call("PUT", "/me/player", body={"device_ids": [device_id], "play": play})


class Jobs(QObject):
    finished = Signal(object, object)

    def __init__(self, workers=WORKERS):
        super().__init__()
        self.tasks = queue.PriorityQueue()
        self.writes = queue.Queue()
        self.order = itertools.count()
        self.on_error = None
        self.finished.connect(self._deliver)
        for _ in range(workers):
            threading.Thread(target=self._work, args=(self.tasks,), daemon=True).start()
        threading.Thread(target=self._work, args=(self.writes,), daemon=True).start()

    def submit(self, fn, done=None, failed=None, priority=5):
        self.tasks.put((priority, next(self.order), fn, done, failed))

    def write(self, fn, done=None, failed=None):
        self.writes.put((0, next(self.order), fn, done, failed))

    def _work(self, tasks):
        while True:
            _, _, fn, done, failed = tasks.get()
            try:
                callback, value = done, fn()
            except Exception as e:
                if not isinstance(e, ApiError):
                    traceback.print_exc()
                callback, value = failed or self.on_error, e
            if callback:
                self.finished.emit(callback, value)

    @Slot(object, object)
    def _deliver(self, callback, value):
        callback(value)


class Art(QObject):
    ready = Signal()

    def __init__(self, store, api, jobs):
        super().__init__()
        self.store, self.api, self.jobs = store, api, jobs
        self.pending = set()
        self.broken = set()
        self.ratio = 1.0
        QPixmapCache.setCacheLimit(96 * 1024)

    def pixmap(self, images, size, radius):
        url = pick_image(images, size * self.ratio)
        if not url:
            return None
        key = f"{url}|{size}|{self.ratio}|{radius}"
        found = QPixmapCache.find(key)
        if found is not None and not found.isNull():
            return found
        if key not in self.pending and key not in self.broken:
            self.pending.add(key)
            pixels = round(size * self.ratio)
            self.jobs.submit(lambda: self._load(url, pixels),
                             lambda image: self._loaded(key, image, size, radius),
                             lambda error: self._failed(key), priority=9)
        return None

    def empty(self, size, radius):
        key = f"empty|{size}|{self.ratio}|{radius}|{isDarkTheme()}"
        found = QPixmapCache.find(key)
        if found is not None and not found.isNull():
            return found
        pixmap = self._canvas(size)
        painter = QPainter(pixmap)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        draw_bar(painter, QRectF(0, 0, size, size), radius)
        painter.end()
        QPixmapCache.insert(key, pixmap)
        return pixmap

    def _canvas(self, size):
        pixmap = QPixmap(round(size * self.ratio), round(size * self.ratio))
        pixmap.setDevicePixelRatio(self.ratio)
        pixmap.fill(Qt.GlobalColor.transparent)
        return pixmap

    def _load(self, url, pixels):
        path = self.store.art_dir / f"{hashlib.sha1(url.encode()).hexdigest()}.img"
        try:
            data = path.read_bytes()
        except OSError:
            data = self.api.image(url)
            tmp = path.with_name(f"{path.name}.{os.getpid()}.{threading.get_ident()}.{secrets.token_hex(4)}.tmp")
            try:
                tmp.write_bytes(data)
                replace_file(tmp, path)
            except OSError:
                tmp.unlink(missing_ok=True)
        image = QImage.fromData(data)
        if image.isNull():
            raise ValueError("unreadable image")
        return image.scaled(pixels, pixels, Qt.AspectRatioMode.KeepAspectRatio,
                            Qt.TransformationMode.SmoothTransformation)

    def _loaded(self, key, image, size, radius):
        self.pending.discard(key)
        pixmap = self._canvas(size)
        painter = QPainter(pixmap)
        painter.setRenderHints(QPainter.RenderHint.Antialiasing | QPainter.RenderHint.SmoothPixmapTransform)
        path = QPainterPath()
        path.addRoundedRect(QRectF(0, 0, size, size), radius, radius)
        painter.setClipPath(path)
        target = QRectF(0, 0, size, size)
        if image.width() != image.height():
            scale = size / max(image.width(), image.height())
            w, h = image.width() * scale, image.height() * scale
            target = QRectF((size - w) / 2, (size - h) / 2, w, h)
        painter.drawImage(target, image)
        painter.end()
        QPixmapCache.insert(key, pixmap)
        self.ready.emit()

    def _failed(self, key):
        self.pending.discard(key)
        self.broken.add(key)


class Loader:
    def __init__(self, jobs, fetch, total, fill, finish, fail, priority=1):
        self.jobs, self.fetch, self.fill, self.finish, self.fail = jobs, fetch, fill, finish, fail
        self.priority = priority
        self.pages = set(range(1, math.ceil(total / PAGE)))
        self.center = 0
        self.inflight = 0
        self.active = True

    def pump(self):
        while self.active and self.pages and self.inflight < WORKERS:
            page = min(self.pages, key=lambda p: abs(p * PAGE + PAGE // 2 - self.center))
            self.pages.discard(page)
            self.inflight += 1
            self.jobs.submit(lambda p=page: self.fetch(p * PAGE), lambda songs, p=page: self._done(p, songs),
                             self._failed, priority=self.priority)
        if self.active and not self.pages and not self.inflight:
            self.active = False
            self.finish()

    def _done(self, page, songs):
        self.inflight -= 1
        if self.active:
            self.fill(page * PAGE, songs)
            self.pump()

    def _failed(self, error):
        self.inflight -= 1
        if self.active:
            self.active = False
            self.fail(error)


class Editor:
    def __init__(self, api):
        self.api = api
        self.snapshots = {}
        self.seen = {}
        self.failed = set()

    def known(self, pid, snapshot):
        self.wrote(pid, snapshot)
        self.failed.discard(pid)

    def wrote(self, pid, snapshot):
        if snapshot:
            self.snapshots[pid] = snapshot
            self.seen.setdefault(pid, set()).add(snapshot)

    def stale(self, pid, snapshot):
        return snapshot in self.seen.get(pid, ()) and snapshot != self.snapshots.get(pid)

    def changed(self, pid):
        self.failed.add(pid)
        return ApiError(MSG_CHANGED, reason="CHANGED")

    def check(self, pid, current=None):
        if pid in self.failed:
            raise ApiError("", reason="SKIPPED")
        snapshot, total = self.api.state(pid)
        if current is None:
            self.seen.setdefault(pid, set()).add(snapshot)
            return total
        if total != len(current):
            raise self.changed(pid)
        unknown = snapshot not in self.seen.get(pid, ())
        if unknown or total <= VERIFY_LIMIT:
            if self.api.all_uris(pid) != list(current):
                raise self.changed(pid)
            if unknown:
                self.wrote(pid, snapshot)
        return total

    def run(self, pid, fn, current=None):
        total = self.check(pid, current)
        try:
            return fn(total)
        except Exception:
            self.failed.add(pid)
            raise

    def add(self, pid, uris, current=None, position=None):
        def run(total):
            at = total if position is None else position
            self.wrote(pid, self.api.add(pid, uris, position))
            if current is None:
                return lambda: self.remove_added(pid, at, uris)
            after = current[:at] + list(uris) + current[at:]
            return lambda: self.remove_rows(pid, list(range(at, at + len(uris))), after)
        return self.run(pid, run, current)

    def remove_added(self, pid, at, uris):
        if pid in self.failed:
            raise ApiError("", reason="SKIPPED")
        current = self.api.all_uris(pid)
        if current[at:at + len(uris)] != list(uris):
            raise self.changed(pid)
        return self.remove_rows(pid, list(range(at, at + len(uris))), current)

    def remove_rows(self, pid, rows, current):
        def run(total):
            drop = set(rows)
            remaining = [uri for i, uri in enumerate(current) if i not in drop]
            if replaceable(current):
                self.wrote(pid, self.api.replace(pid, remaining))
            else:
                targets = {current[i] for i in drop if current[i]}
                self.wrote(pid, self.api.remove(pid, list(targets)))
                for start, batch in runs([(i, uri) for i, uri in enumerate(remaining) if uri in targets]):
                    self.wrote(pid, self.api.add(pid, batch, start))
            removed = [(i, current[i]) for i in sorted(drop)]
            return lambda: self.insert_rows(pid, removed, remaining)
        return self.run(pid, run, current)

    def insert_rows(self, pid, entries, current):
        def run(total):
            for start, batch in runs(entries):
                self.wrote(pid, self.api.add(pid, batch, start))
            after = list(current)
            for index, uri in entries:
                after.insert(index, uri)
            return lambda: self.remove_rows(pid, [i for i, _ in entries], after)
        return self.run(pid, run, current)

    def reorder(self, pid, current, order, fast=False):
        def run(total):
            target = [current[i] for i in order]
            moves = plan_moves(order)
            if moves and (fast or (len(moves) > 1 and replaceable(current))):
                self.wrote(pid, self.api.replace(pid, target))
            else:
                for start, before, length in moves:
                    self.wrote(pid, self.api.move(pid, start, before, length))
            back = [0] * len(order)
            for position, index in enumerate(order):
                back[index] = position
            return lambda: self.reorder(pid, target, back, fast)
        return self.run(pid, run, current)

    def edit(self, pid, old, new):
        def run(total):
            body = dict(new)
            if "description" in body and not body["description"].strip():
                body["description"] = " "
            self.api.edit(pid, body)
            self.wrote(pid, self.api.state(pid)[0])
            return lambda: self.edit(pid, new, old)
        return self.run(pid, run)

    def create(self, specs):
        made = []
        for name, uris, public in specs:
            playlist = self.api.create(name, "", public)
            uris = list(uris)
            self.wrote(playlist["id"], self.api.add(playlist["id"], uris) if uris else playlist.get("snapshot_id"))
            made.append(playlist)
        ids = [playlist["id"] for playlist in made]
        return made, lambda: [self.api.unfollow(pid) for pid in ids]

    def delete(self, pid):
        self.api.unfollow(pid)
        return lambda: self.api.follow(pid)

    def like(self, uris, liked):
        self.api.set_liked(uris, liked)
        return lambda: self.api.set_liked(uris, not liked)


class Feed:
    def __init__(self, jobs, model, center, loaded, failed, priority=0):
        self.jobs, self.model, self.center = jobs, model, center
        self.loaded, self.failed, self.priority = loaded, failed, priority
        self.token = None
        self.loader = None
        self.complete = False

    def stop(self):
        if self.loader:
            self.loader.active = False
        self.loader = None
        self.token = None
        self.complete = False

    def show(self, songs):
        self.stop()
        self.model.set_songs(songs)
        self.finish()

    def start(self, fetch, expected=0, reuse=None, keep=False):
        self.stop()
        token = self.token = object()
        if not keep:
            self.model.reset(expected)

        def first():
            page = fetch(0)
            items = page.get("items") or []
            return page.get("total", len(items)), [song_from_item(item) for item in items]

        def got(result):
            if token is not self.token:
                return
            total, songs = result
            if reuse and reuse(total, songs):
                return
            if keep or total != self.model.rowCount():
                self.model.reset(total)
            self.model.fill(0, songs)
            self.loader = Loader(self.jobs, lambda offset: [song_from_item(item) for item in fetch(offset)["items"]],
                                 total, self.model.fill, lambda: token is self.token and self.finish(),
                                 lambda error: token is self.token and self.fail(error), self.priority + 1)
            self.loader.center = self.center()
            self.loader.pump()

        self.jobs.submit(first, got, lambda error: token is self.token and self.fail(error), self.priority)

    def finish(self):
        self.complete = True
        self.loader = None
        self.loaded()

    def fail(self, error):
        self.loader = None
        self.token = None
        self.failed(error)

    def focus(self):
        if self.loader and self.loader.active:
            self.loader.center = self.center()


class SidebarModel(QAbstractListModel):
    rebuilt = Signal()

    def __init__(self):
        super().__init__()
        self.playlists = []
        self.rows = []
        self.user_id = ""
        self.query = ""
        self.liked_total = None
        self.rebuild()

    def editable(self, playlist):
        return bool(playlist) and (playlist["owner_id"] == self.user_id or playlist["collaborative"])

    def owned(self, playlist):
        return bool(playlist) and playlist["owner_id"] == self.user_id

    def set_user(self, user_id):
        self.user_id = user_id
        self.rebuild()

    def set_query(self, text):
        self.query = text.strip().casefold()
        self.rebuild()

    def reset(self, playlists):
        self.playlists = list(playlists)
        self.rebuild()

    def find(self, pid):
        return next((p for p in self.playlists if p and p["id"] == pid), None)

    def update(self, playlist):
        self.playlists = [playlist if p and p["id"] == playlist["id"] else p for p in self.playlists]
        self.rebuild()

    def remove(self, pid):
        self.playlists = [p for p in self.playlists if not p or p["id"] != pid]
        self.rebuild()

    def insert(self, playlist):
        self.playlists.insert(0, playlist)
        self.rebuild()

    def editable_playlists(self):
        return sorted((p for p in self.playlists if self.editable(p)), key=lambda p: p["name"].casefold())

    def rebuild(self):
        mine, followed, waiting = [], [], 0
        for playlist in self.playlists:
            if playlist is None:
                waiting += 0 if self.query else 1
            elif not self.query or self.query in playlist["name"].casefold():
                (mine if self.editable(playlist) else followed).append(playlist)
        rows = []
        if mine or waiting:
            rows += [("header", "Your playlists")] + [("playlist", p) for p in mine] + [("placeholder", None)] * waiting
        if followed:
            rows += [("header", "Followed")] + [("playlist", p) for p in followed]
        library = [("library", key) for key, name in LIBRARY_NAMES.items()
                   if not self.query or self.query in name.casefold()]
        if library:
            rows += [("header", "Library")] + library
        self.beginResetModel()
        self.rows = rows
        self.endResetModel()
        self.rebuilt.emit()

    def row_of(self, key):
        for i, (kind, value) in enumerate(self.rows):
            if kind == "playlist" and key == ("playlist", value["id"]) or kind == "library" and key == (kind, value):
                return i
        return -1

    def rowCount(self, parent=QModelIndex()):
        return 0 if parent.isValid() else len(self.rows)

    def data(self, index, role=ROLE.DisplayRole):
        kind, value = self.rows[index.row()]
        if role == KIND_ROLE:
            return kind
        if role == ROLE.UserRole:
            return value
        if kind == "header":
            return value.upper() if role == ROLE.DisplayRole else None
        if kind == "placeholder":
            return None
        if kind == "library":
            name, images, icon = LIBRARY_NAMES[value], [], LIBRARY_ICONS[value]
            count = str(self.liked_total) if value == LIKED and self.liked_total is not None else ""
            tip = name
        else:
            name, images, icon = value["name"], value["images"], FluentIcon.MUSIC
            editable = self.editable(value)
            count = str(value["total"]) if editable else ""
            tip = name if editable else f"{name}\nBy {value['owner_name']}. View only."
        if role == ROLE.DisplayRole:
            return name
        if role == ROLE.ToolTipRole:
            return tip
        if role == PAINT_ROLE:
            return name, count, images, icon
        return None

    def flags(self, index):
        kind, value = self.rows[index.row()]
        if kind in ("header", "placeholder"):
            return Qt.ItemFlag.NoItemFlags
        flags = Qt.ItemFlag.ItemIsEnabled | Qt.ItemFlag.ItemIsSelectable
        if kind == "playlist" and self.editable(value):
            flags |= Qt.ItemFlag.ItemIsDropEnabled
        return flags


class SongModel(QAbstractTableModel):
    HEADERS = ["#", "Title", "Artist", "Album", "Date added", "Length"]

    def __init__(self, art):
        super().__init__()
        self.art = art
        self.songs = []
        self.added_header = "Date added"

    def rowCount(self, parent=QModelIndex()):
        return 0 if parent.isValid() else len(self.songs)

    def columnCount(self, parent=QModelIndex()):
        return 0 if parent.isValid() else len(self.HEADERS)

    def headerData(self, section, orientation, role=ROLE.DisplayRole):
        if orientation != Qt.Orientation.Horizontal:
            return None
        if role == ROLE.DisplayRole:
            return self.added_header if section == 4 else self.HEADERS[section]
        if role == ROLE.TextAlignmentRole and section in (0, 5):
            return int(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        return None

    def data(self, index, role=ROLE.DisplayRole):
        song = self.songs[index.row()]
        if role == ROLE.UserRole:
            return song
        if song is None:
            return None
        column = index.column()
        if role in (ROLE.DisplayRole, ROLE.ToolTipRole):
            if role == ROLE.ToolTipRole and column not in (1, 2, 3):
                return None
            if column == 0:
                return str(index.row() + 1)
            if column == 1:
                return song["name"]
            if column == 2:
                return ", ".join(song["artists"])
            if column == 3:
                return song["album"]
            if column == 4:
                return format_added(song["added_at"])
            return format_length(song["duration_ms"])
        if role == ROLE.DecorationRole and column == 1:
            return self.art.pixmap(song["images"], THUMB, 4) or self.art.empty(THUMB, 4)
        if role == ROLE.TextAlignmentRole and column in (0, 5):
            return int(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        if role == ROLE.ForegroundRole and (column == 0 or not song["uri"]):
            return text_color(True)
        return None

    def flags(self, index):
        if not index.isValid():
            return Qt.ItemFlag.ItemIsDropEnabled
        return Qt.ItemFlag.ItemIsEnabled | Qt.ItemFlag.ItemIsSelectable | Qt.ItemFlag.ItemIsDragEnabled

    def mimeTypes(self):
        return [SONG_MIME]

    def supportedDragActions(self):
        return Qt.DropAction.CopyAction | Qt.DropAction.MoveAction

    def supportedDropActions(self):
        return Qt.DropAction.CopyAction | Qt.DropAction.MoveAction

    def mimeData(self, indexes):
        rows = sorted({index.row() for index in indexes if self.songs[index.row()]})
        return song_mime("table", rows, [self.songs[row] for row in rows])

    def dropMimeData(self, data, action, row, column, parent):
        return False

    def uris(self):
        return [song["uri"] if song else "" for song in self.songs]

    def reset(self, total):
        self.set_songs([None] * total)

    def set_songs(self, songs):
        self.beginResetModel()
        self.songs = list(songs)
        self.endResetModel()

    def fill(self, offset, songs):
        end = min(offset + len(songs), len(self.songs))
        if end > offset:
            self.songs[offset:end] = songs[:end - offset]
            self.dataChanged.emit(self.index(offset, 0), self.index(end - 1, len(self.HEADERS) - 1))

    def insert(self, position, songs):
        if songs:
            self.beginInsertRows(QModelIndex(), position, position + len(songs) - 1)
            self.songs[position:position] = songs
            self.endInsertRows()

    def remove_rows(self, rows):
        for start, block in reversed(runs([(row, row) for row in sorted(set(rows))])):
            self.beginRemoveRows(QModelIndex(), start, start + len(block) - 1)
            del self.songs[start:start + len(block)]
            self.endRemoveRows()

    def reorder(self, order):
        self.layoutAboutToBeChanged.emit()
        position = [0] * len(order)
        for new, old in enumerate(order):
            position[old] = new
        before = self.persistentIndexList()
        after = [self.index(position[index.row()], index.column()) for index in before]
        self.songs = [self.songs[i] for i in order]
        self.changePersistentIndexList(before, after)
        self.layoutChanged.emit()


class SongProxy(QSortFilterProxyModel):
    def __init__(self):
        super().__init__()
        self.query = ""
        self.rank = None

    def set_query(self, text):
        self.beginFilterChange()
        self.query = text.strip().casefold()
        self.endFilterChange(QSortFilterProxyModel.Direction.Rows)

    def set_rank(self, rank):
        self.rank = rank
        self.invalidate()
        self.sort(0 if rank else -1)

    def filterAcceptsRow(self, row, parent):
        if not self.query:
            return True
        song = self.sourceModel().songs[row]
        return bool(song) and self.query in f"{song['name']} {' '.join(song['artists'])} {song['album']}".casefold()

    def lessThan(self, left, right):
        if not self.rank:
            return left.row() < right.row()
        return self.rank[left.row()] < self.rank[right.row()]


class SourceModel(QAbstractListModel):
    def __init__(self):
        super().__init__()
        self.songs = []
        self.total = None
        self.requested = set()
        self.in_playlist = set()

    def rowCount(self, parent=QModelIndex()):
        return 0 if parent.isValid() else len(self.songs)

    def data(self, index, role=ROLE.DisplayRole):
        song = self.songs[index.row()]
        if role == ROLE.UserRole:
            return song
        if song is None:
            return None
        if role == ROLE.DisplayRole:
            return song["name"]
        if role == ROLE.ToolTipRole:
            return "\n".join(filter(None, [song["name"], ", ".join(song["artists"]), song["album"]]))
        return None

    def flags(self, index):
        flags = Qt.ItemFlag.ItemIsEnabled | Qt.ItemFlag.ItemIsSelectable
        return flags | Qt.ItemFlag.ItemIsDragEnabled if addable(self.songs[index.row()]) else flags

    def mimeTypes(self):
        return [SONG_MIME]

    def supportedDragActions(self):
        return Qt.DropAction.CopyAction

    def mimeData(self, indexes):
        rows = sorted({index.row() for index in indexes if addable(self.songs[index.row()])})
        return song_mime("pane", rows, [self.songs[row] for row in rows])

    def uris(self):
        return [song["uri"] if song else "" for song in self.songs]

    def set_songs(self, songs):
        self.beginResetModel()
        self.songs, self.total, self.requested = list(songs), None, set()
        self.endResetModel()

    def reset(self, total):
        self.set_songs([None] * total)

    def clear(self):
        self.set_songs([])

    def fill(self, offset, songs):
        end = min(offset + len(songs), len(self.songs))
        if end > offset:
            self.songs[offset:end] = songs[:end - offset]
            self.dataChanged.emit(self.index(offset), self.index(end - 1))

    def reserve(self, end):
        if self.total is not None:
            end = min(end, self.total)
        if end > len(self.songs):
            self.beginInsertRows(QModelIndex(), len(self.songs), end - 1)
            self.songs += [None] * (end - len(self.songs))
            self.endInsertRows()

    def place(self, offset, songs, total):
        if len(songs) < SEARCH_PAGE:
            total = min(total, offset + len(songs))
        self.total = total
        if len(self.songs) > total:
            self.beginRemoveRows(QModelIndex(), total, len(self.songs) - 1)
            del self.songs[total:]
            self.endRemoveRows()
        self.fill(offset, songs)

    def remove_rows(self, rows):
        for start, block in reversed(runs([(row, row) for row in sorted(set(rows))])):
            self.beginRemoveRows(QModelIndex(), start, start + len(block) - 1)
            del self.songs[start:start + len(block)]
            self.endRemoveRows()

    def set_in_playlist(self, uris):
        self.in_playlist = set(uris)
        if self.songs:
            self.dataChanged.emit(self.index(0), self.index(len(self.songs) - 1))


class SidebarDelegate(ListItemDelegate):
    def __init__(self, view, art):
        super().__init__(view)
        self.art = art

    def sizeHint(self, option, index):
        return QSize(option.rect.width(), 30 if index.data(KIND_ROLE) == "header" else ROW_HEIGHT)

    def initStyleOption(self, option, index):
        super().initStyleOption(option, index)
        option.text = ""
        option.icon = QIcon()
        option.features &= ~QStyleOptionViewItem.ViewItemFeature.HasDecoration

    def paint(self, painter, option, index):
        kind = index.data(KIND_ROLE)
        painter.save()
        if kind == "header":
            painter.setFont(getFont(11, QFont.Weight.DemiBold))
            painter.setPen(text_color(True))
            painter.drawText(option.rect.adjusted(12, 0, -8, -6),
                             Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignBottom, index.data(ROLE.DisplayRole))
            painter.restore()
            return
        painter.restore()
        if kind != "placeholder":
            super().paint(painter, option, index)
        painter.save()
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        rect = option.rect
        art = QRect(rect.left() + 12, rect.center().y() - THUMB // 2, THUMB, THUMB)
        left, right = art.right() + 10, rect.right() - 12
        if kind == "placeholder":
            draw_bar(painter, art)
            draw_bar(painter, QRect(left, rect.center().y() - 5, int((right - left) * 0.6), 10))
        else:
            name, count, images, icon = index.data(PAINT_ROLE)
            pixmap = self.art.pixmap(images, THUMB, 4) if images else None
            if pixmap:
                painter.drawPixmap(art.topLeft(), pixmap)
            else:
                draw_bar(painter, art)
                icon.render(painter, QRectF(art).adjusted(5, 5, -5, -5))
            middle = Qt.AlignmentFlag.AlignVCenter
            if count:
                painter.setFont(getFont(12))
                painter.setPen(text_color(True))
                width = painter.fontMetrics().horizontalAdvance(count)
                painter.drawText(QRect(right - width, rect.top(), width, rect.height()),
                                 middle | Qt.AlignmentFlag.AlignRight, count)
                right -= width + 10
            painter.setFont(getFont(13))
            painter.setPen(text_color())
            painter.drawText(QRect(left, rect.top(), right - left, rect.height()), middle | Qt.AlignmentFlag.AlignLeft,
                             painter.fontMetrics().elidedText(name, Qt.TextElideMode.ElideRight, right - left))
        painter.restore()


class SongDelegate(TableItemDelegate):
    def initStyleOption(self, option, index):
        super().initStyleOption(option, index)
        option.decorationSize = QSize(THUMB, THUMB)

    def paint(self, painter, option, index):
        super().paint(painter, option, index)
        if index.data(ROLE.UserRole) is not None:
            return
        painter.save()
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        rect, column = option.rect, index.column()
        middle = rect.center().y()
        if column == 1:
            art = QRect(rect.left() + 4, middle - THUMB // 2, THUMB, THUMB)
            draw_bar(painter, art)
            draw_bar(painter, QRect(art.right() + 10, middle - 4, int((rect.width() - THUMB - 24) * 0.6), 8))
        elif column > 1:
            draw_bar(painter, QRect(rect.left() + 8, middle - 4, int((rect.width() - 16) * 0.55), 8))
        painter.restore()


class SourceDelegate(ListItemDelegate):
    def __init__(self, view, art, model):
        super().__init__(view)
        self.art, self.model = art, model
        self.can_add = False

    def sizeHint(self, option, index):
        return QSize(option.rect.width(), SOURCE_THUMB + 14)

    def initStyleOption(self, option, index):
        super().initStyleOption(option, index)
        option.text = ""
        option.icon = QIcon()
        option.features &= ~QStyleOptionViewItem.ViewItemFeature.HasDecoration

    @staticmethod
    def button_rect(rect):
        return QRect(rect.right() - 36, rect.center().y() - 14, 28, 28)

    def paint(self, painter, option, index):
        song = index.data(ROLE.UserRole)
        if song is not None:
            super().paint(painter, option, index)
        painter.save()
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        rect = option.rect
        art = QRect(rect.left() + 10, rect.center().y() - SOURCE_THUMB // 2, SOURCE_THUMB, SOURCE_THUMB)
        show_button = self.can_add and addable(song)
        right = self.button_rect(rect).left() - 8 if show_button else rect.right() - 10
        text = QRect(art.right() + 10, art.top() - 2, right - art.right() - 10, SOURCE_THUMB + 4)
        if song is None:
            draw_bar(painter, art)
            draw_bar(painter, QRect(text.left(), text.top() + 6, int(text.width() * 0.7), 9))
            draw_bar(painter, QRect(text.left(), text.top() + 22, int(text.width() * 0.4), 7))
            painter.restore()
            return
        painter.drawPixmap(art.topLeft(), self.art.pixmap(song["images"], SOURCE_THUMB, 4)
                           or self.art.empty(SOURCE_THUMB, 4))
        if song["uri"] in self.model.in_playlist:
            painter.setFont(getFont(11))
            painter.setPen(text_color(True))
            label = "In playlist"
            width = painter.fontMetrics().horizontalAdvance(label)
            painter.drawText(QRect(text.right() - width, text.top(), width, text.height()),
                             Qt.AlignmentFlag.AlignVCenter | Qt.AlignmentFlag.AlignRight, label)
            text.setRight(text.right() - width - 10)
        draw_lines(painter, text, song["name"], ", ".join(song["artists"]))
        if show_button:
            button = self.button_rect(rect)
            if self.hoverRow == index.row():
                painter.setPen(Qt.PenStyle.NoPen)
                painter.setBrush(placeholder_color())
                painter.drawRoundedRect(QRectF(button), 5, 5)
            FluentIcon.ADD.render(painter, QRectF(button).adjusted(8, 8, -8, -8))
        painter.restore()


class SidebarView(ListView):
    dropped = Signal(object, list)

    def __init__(self):
        super().__init__()
        self.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
        self.setAcceptDrops(True)
        self.setDragDropMode(QAbstractItemView.DragDropMode.DropOnly)
        self.setDropIndicatorShown(False)
        self.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.setSelectRightClickedRow(True)
        self.setVerticalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)

    def _target(self, event):
        index = self.indexAt(event.position().toPoint())
        if index.isValid() and index.flags() & Qt.ItemFlag.ItemIsDropEnabled:
            return index
        return None

    def dragEnterEvent(self, event):
        if event.mimeData().hasFormat(SONG_MIME):
            event.acceptProposedAction()
        else:
            event.ignore()

    def dragMoveEvent(self, event):
        index = self._target(event)
        self._setHoverRow(index.row() if index else -1)
        if index:
            event.setDropAction(Qt.DropAction.CopyAction)
            event.accept()
        else:
            event.ignore()

    def dragLeaveEvent(self, event):
        self._setHoverRow(-1)

    def dropEvent(self, event):
        index = self._target(event)
        self._setHoverRow(-1)
        if not index:
            event.ignore()
            return
        data = json.loads(bytes(event.mimeData().data(SONG_MIME)).decode())
        event.setDropAction(Qt.DropAction.CopyAction)
        event.accept()
        self.dropped.emit(index.data(ROLE.UserRole), data["songs"])


class SongTable(TableView):
    reorder_requested = Signal(list, int)
    insert_requested = Signal(list, int)

    def __init__(self):
        super().__init__()
        self.editable = False
        self.reorderable = False
        self.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
        self.setDragEnabled(True)
        self.setAcceptDrops(True)
        self.setDragDropMode(QAbstractItemView.DragDropMode.DragDrop)
        self.setDefaultDropAction(Qt.DropAction.MoveAction)
        self.setDropIndicatorShown(True)
        self.setDragDropOverwriteMode(False)
        self.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.setSelectRightClickedRow(True)
        self.setWordWrap(False)
        self.setIconSize(QSize(THUMB, THUMB))
        self.setVerticalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)
        self.verticalHeader().hide()
        self.verticalHeader().setDefaultSectionSize(ROW_HEIGHT)
        self.setItemDelegate(SongDelegate(self))
        metrics = QFontMetrics(getFont(13))
        fit = lambda *texts: max(metrics.horizontalAdvance(text) for text in texts) + 42
        chars = lambda count: fit(SAMPLE_TEXT[:count])
        self.widths = [fit("0000"), chars(23) + THUMB + 8, chars(18), chars(25),
                       fit("Date added", "12/31/2025", "6 days ago"), fit("Length", "59:59")]
        self.floors = {1: chars(12) + THUMB + 8, 2: chars(9), 3: chars(9)}
        self.manual = self.fitting = False
        header = self.horizontalHeader()
        header.setStretchLastSection(False)
        header.setMinimumSectionSize(40)
        header.setDefaultAlignment(Qt.AlignmentFlag.AlignLeft | Qt.AlignmentFlag.AlignVCenter)
        header.sectionResized.connect(self._resized)

    def _resized(self, *_):
        if not self.fitting:
            self.manual = True

    def setModel(self, model):
        super().setModel(model)
        self.horizontalHeader().setSectionResizeMode(QHeaderView.ResizeMode.Interactive)
        self.fit(True)

    def fit(self, force=False):
        if not self.model() or (self.manual and not force):
            return
        widths = list(self.widths)
        spare = self.viewport().width() - 14 - sum(widths)
        if spare >= 0:
            widths[1] += spare
        else:
            give = {column: widths[column] - floor for column, floor in self.floors.items()}
            total = sum(give.values())
            cut = min(-spare, total)
            for column, room in give.items():
                widths[column] -= round(cut * room / total) if total else 0
        self.fitting = True
        for column, width in enumerate(widths):
            self.setColumnWidth(column, width)
        self.fitting = False

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self.fit()

    def selected_rows(self):
        proxy = self.model()
        return sorted({proxy.mapToSource(index).row() for index in self.selectionModel().selectedRows()})

    def center_row(self):
        index = self.indexAt(self.viewport().rect().center())
        return self.model().mapToSource(index).row() if index.isValid() else 0

    def startDrag(self, actions):
        start_song_drag(self, actions, self.model().sourceModel().art)

    def _drop_row(self, event):
        proxy = self.model()
        index = self.indexAt(event.position().toPoint())
        if not index.isValid():
            return proxy.sourceModel().rowCount()
        row = index.row()
        if event.position().y() > self.visualRect(index).center().y():
            row += 1
        if row >= proxy.rowCount():
            return proxy.sourceModel().rowCount()
        return proxy.mapToSource(proxy.index(row, 0)).row()

    def _allowed(self, event):
        if not self.editable or not event.mimeData().hasFormat(SONG_MIME):
            return False
        return self.reorderable or event.source() is not self

    def dragEnterEvent(self, event):
        if self._allowed(event):
            super().dragEnterEvent(event)
            event.acceptProposedAction()
        else:
            event.ignore()

    def dragMoveEvent(self, event):
        if self._allowed(event):
            super().dragMoveEvent(event)
            event.setDropAction(Qt.DropAction.CopyAction)
            event.accept()
        else:
            event.ignore()

    def dropEvent(self, event):
        if not self._allowed(event):
            event.ignore()
            return
        data = json.loads(bytes(event.mimeData().data(SONG_MIME)).decode())
        row = self._drop_row(event)
        event.setDropAction(Qt.DropAction.CopyAction)
        event.accept()
        self.setState(QAbstractItemView.State.NoState)
        self.viewport().update()
        if event.source() is self:
            self.reorder_requested.emit(data["rows"], row)
        else:
            self.insert_requested.emit(data["songs"], row)


class SourceView(ListView):
    add_clicked = Signal(int)

    def __init__(self):
        super().__init__()
        self.setDragEnabled(True)
        self.setDragDropMode(QAbstractItemView.DragDropMode.DragOnly)
        self.setSelectionMode(QAbstractItemView.SelectionMode.ExtendedSelection)
        self.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.setSelectRightClickedRow(True)
        self.setVerticalScrollMode(QAbstractItemView.ScrollMode.ScrollPerPixel)

    def startDrag(self, actions):
        start_song_drag(self, actions, self.itemDelegate().art)

    def mouseReleaseEvent(self, event):
        index = self.indexAt(event.position().toPoint())
        hit = (event.button() == Qt.MouseButton.LeftButton and index.isValid() and self.itemDelegate().can_add
               and SourceDelegate.button_rect(self.visualRect(index)).contains(event.position().toPoint()))
        super().mouseReleaseEvent(event)
        if hit:
            self.add_clicked.emit(index.row())


def glyph_font(pixels):
    font = QFont()
    font.setFamilies(["Segoe Fluent Icons", "Segoe MDL2 Assets"])
    font.setPixelSize(max(1, round(pixels)))
    return font


def draw_glyph(painter, rect, char, color):
    painter.save()
    painter.setFont(glyph_font(QRectF(rect).height()))
    painter.setPen(QColor(color))
    painter.drawText(QRectF(rect), Qt.AlignmentFlag.AlignCenter, char)
    painter.restore()


class GlyphEngine(QIconEngine):
    def __init__(self, char, color):
        super().__init__()
        self.char, self.color = char, QColor(color)

    def paint(self, painter, rect, mode, state):
        draw_glyph(painter, rect, self.char, self.color)

    def pixmap(self, size, mode, state):
        pixmap = QPixmap(size)
        pixmap.fill(Qt.GlobalColor.transparent)
        painter = QPainter(pixmap)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        self.paint(painter, QRect(0, 0, size.width(), size.height()), mode, state)
        painter.end()
        return pixmap

    def clone(self):
        return GlyphEngine(self.char, self.color)


class Glyph(FluentIconBase):
    def __init__(self, char):
        self.char = char

    def path(self, theme=Theme.AUTO):
        return ""

    @staticmethod
    def tone(theme=Theme.AUTO):
        dark = isDarkTheme() if theme == Theme.AUTO else theme == Theme.DARK
        return QColor(255, 255, 255) if dark else QColor(0, 0, 0)

    def icon(self, theme=Theme.AUTO, color=None):
        return QIcon(GlyphEngine(self.char, color or self.tone(theme)))

    def render(self, painter, rect, theme=Theme.AUTO, indexes=None, **attributes):
        draw_glyph(painter, rect, self.char, attributes.get("fill") or self.tone(theme))


PLAY_GLYPH, PAUSE_GLYPH = Glyph(""), Glyph("")
PREVIOUS_GLYPH, NEXT_GLYPH = Glyph(""), Glyph("")
SHUFFLE_GLYPH, REPEAT_GLYPH, REPEAT_ONE_GLYPH = Glyph(""), Glyph(""), Glyph("")
HEART_GLYPH, HEART_FILL_GLYPH = Glyph(""), Glyph("")
ADD_GLYPH, SPEAKER_GLYPH, HELP_GLYPH = Glyph(""), Glyph(""), Glyph("")
VOLUME_GLYPHS = [Glyph(""), Glyph(""), Glyph(""), Glyph("")]


def placeholder_art(size, icon=None):
    side = size * 2
    pixmap = QPixmap(side, side)
    pixmap.fill(Qt.GlobalColor.transparent)
    painter = QPainter(pixmap)
    painter.setRenderHint(QPainter.RenderHint.Antialiasing)
    draw_bar(painter, QRectF(0, 0, side, side), 0)
    if icon:
        inset = side * 0.3
        icon.render(painter, QRectF(0, 0, side, side).adjusted(inset, inset, -inset, -inset))
    painter.end()
    return pixmap


def set_art(label, pixmap, size, icon=None):
    label.setImage(pixmap if pixmap is not None else placeholder_art(size, icon))
    label.setFixedSize(size, size)


def tip(widget, text, delay=300):
    widget.setToolTip(text)
    widget.installEventFilter(ToolTipFilter(widget, delay))
    return widget


class ElidedLabel(BodyLabel):
    def __init__(self, size=14, weight=QFont.Weight.Normal, secondary=False):
        super().__init__()
        self.full, self.link = "", ""
        self.setFont(getFont(size, weight))
        if secondary:
            self.setTextColor(QColor(0, 0, 0, 158), QColor(255, 255, 255, 170))
        self.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Fixed)
        self.setMinimumWidth(30)
        self.installEventFilter(ToolTipFilter(self, 500))

    def set_text(self, text, link=""):
        self.full, self.link = text or "", link
        self.setCursor(Qt.CursorShape.PointingHandCursor if link else Qt.CursorShape.ArrowCursor)
        self.elide()

    def elide(self):
        shown = self.fontMetrics().elidedText(self.full, Qt.TextElideMode.ElideRight, max(10, self.width()))
        self.setText(shown)
        self.setToolTip(self.full if shown != self.full else "")

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self.elide()

    def enterEvent(self, event):
        super().enterEvent(event)
        self.underline(bool(self.link))

    def leaveEvent(self, event):
        super().leaveEvent(event)
        self.underline(False)

    def underline(self, on):
        font = self.font()
        if font.underline() != on:
            font.setUnderline(on)
            self.setFont(font)

    def mouseReleaseEvent(self, event):
        super().mouseReleaseEvent(event)
        if (self.link and event.button() == Qt.MouseButton.LeftButton
                and self.rect().contains(event.position().toPoint())):
            QDesktopServices.openUrl(QUrl(self.link))


class Surface(QWidget):
    def __init__(self, child):
        super().__init__()
        layout = QVBoxLayout(self)
        layout.setContentsMargins(0, 0, 0, 0)
        layout.addWidget(child)

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        dark = isDarkTheme()
        painter.setPen(QColor(0, 0, 0, 50) if dark else QColor(0, 0, 0, 20))
        painter.setBrush(QColor(255, 255, 255, 9) if dark else QColor(255, 255, 255, 150))
        painter.drawRoundedRect(QRectF(self.rect()).adjusted(0.5, 0.5, -0.5, -0.5), 8, 8)


class StateButton(TransparentToolButton):
    on = False
    dot = True

    def set_on(self, on, icon=None, text=None):
        self.on = on
        if icon is not None:
            self.setIcon(icon)
        if text:
            self.setToolTip(text)
        self.update()

    def _drawIcon(self, icon, painter, rect, state=QIcon.State.Off):
        if self.on and isinstance(icon, Glyph) and self.isEnabled():
            icon.render(painter, rect, fill=themeColor())
            return
        super()._drawIcon(icon, painter, rect, state)

    def paintEvent(self, event):
        super().paintEvent(event)
        if self.on and self.dot and self.isEnabled():
            painter = QPainter(self)
            painter.setRenderHint(QPainter.RenderHint.Antialiasing)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(themeColor())
            painter.drawEllipse(QPointF(self.width() / 2, self.height() - 4), 2, 2)


def state_button(icon, text, dot=True):
    button = StateButton()
    button.setIcon(icon)
    button.dot = dot
    return tip(button, text)


class PlayerSlider(Slider):
    committed = Signal(int)

    def __init__(self, wheel=False):
        super().__init__(Qt.Orientation.Horizontal)
        self.dragging = False
        self.wheel = wheel
        self.handle.pressed.connect(self._grab)
        self.handle.released.connect(self._commit)

    def _grab(self):
        self.dragging = True

    def _commit(self):
        if self.dragging:
            self.dragging = False
            self.committed.emit(self.value())

    def mousePressEvent(self, event):
        self.dragging = True
        super().mousePressEvent(event)

    def mouseReleaseEvent(self, event):
        super().mouseReleaseEvent(event)
        self._commit()

    def wheelEvent(self, event):
        if not self.wheel:
            event.ignore()
            return
        super().wheelEvent(event)
        self.committed.emit(self.value())


class ConnectPage(QWidget):
    connect_requested = Signal(str)
    cancel_requested = Signal()
    check_requested = Signal(str)

    def __init__(self, parent=None):
        super().__init__(parent)
        scroll = ScrollArea(self)
        scroll.setWidgetResizable(True)
        holder = QWidget()
        column = QWidget(holder)
        column.setMaximumWidth(660)
        outer = QHBoxLayout(holder)
        outer.setContentsMargins(24, 24, 24, 24)
        outer.addStretch(1)
        outer.addWidget(column, 10)
        outer.addStretch(1)
        scroll.setWidget(holder)
        scroll.enableTransparentBackground()
        QVBoxLayout(self).addWidget(scroll)
        self.layout().setContentsMargins(0, 0, 0, 0)

        self.form = QVBoxLayout(column)
        self.form.setSpacing(12)
        self.form.addWidget(TitleLabel("Connect your Spotify"))
        intro = BodyLabel("This app talks to Spotify through a free developer app that you own. Setting it up "
                          "takes about two minutes, and you only do it once.")
        intro.setWordWrap(True)
        self.form.addWidget(intro)
        self.form.addSpacing(4)

        dashboard = PushButton("Open the dashboard")
        dashboard.clicked.connect(lambda: QDesktopServices.openUrl(QUrl(DASHBOARD_URL)))
        card = self._card(1, "Open the Spotify Developer Dashboard",
                          "Log in with your Spotify account. If it asks, accept the developer terms.")
        card.addWidget(dashboard, 0, Qt.AlignmentFlag.AlignLeft)

        card = self._card(2, "Create an app",
                          "Press Create app and fill in the form. Copy each value with its button.")
        grid = QGridLayout()
        grid.setHorizontalSpacing(8)
        grid.setVerticalSpacing(8)
        grid.setColumnStretch(1, 1)
        for row, (label, value) in enumerate((("App name", APP_NAME), ("App description", APP_DESCRIPTION),
                                              ("Redirect URI", REDIRECT_URI))):
            field = LineEdit()
            field.setText(value)
            field.setReadOnly(True)
            copy = PushButton("Copy")
            copy.clicked.connect(lambda _=False, text=value, name=label: self._copy(text, name))
            grid.addWidget(BodyLabel(label), row, 0)
            grid.addWidget(field, row, 1)
            grid.addWidget(copy, row, 2)
        card.addLayout(grid)
        after = BodyLabel("Press Add next to the redirect URI. Under \"Which API/SDKs are you planning to use?\" "
                          "tick Web API. Accept the terms and press Save.")
        after.setWordWrap(True)
        card.addWidget(after)

        card = self._card(3, "Paste the Client ID",
                          "On your new app's page, press Settings and copy the Client ID. When you come back "
                          "here, it fills in by itself.")
        row = QHBoxLayout()
        row.setSpacing(8)
        self.client_id = LineEdit()
        self.client_id.setPlaceholderText("Client ID")
        self.client_id.setClearButtonEnabled(True)
        self.client_id.returnPressed.connect(self._submit)
        self.client_id.textChanged.connect(self._changed)
        self.connect_button = PrimaryPushButton("Connect")
        self.connect_button.setEnabled(False)
        self.connect_button.clicked.connect(self._submit)
        row.addWidget(self.client_id, 1)
        row.addWidget(self.connect_button)
        card.addLayout(row)
        self.check = CaptionLabel()
        self.check.setWordWrap(True)
        self.check.hide()
        card.addWidget(self.check)

        self.waiting = QWidget()
        waiting = QVBoxLayout(self.waiting)
        waiting.setContentsMargins(0, 4, 0, 0)
        waiting.setSpacing(6)
        line = QHBoxLayout()
        ring = IndeterminateProgressRing()
        ring.setFixedSize(20, 20)
        ring.setStrokeWidth(3)
        cancel = PushButton("Cancel")
        cancel.clicked.connect(self.cancel_requested)
        line.addWidget(ring)
        line.addWidget(BodyLabel("Approve the request in your browser."))
        line.addStretch(1)
        line.addWidget(cancel)
        waiting.addLayout(line)
        hint = CaptionLabel("If the browser says \"INVALID_CLIENT: Invalid redirect URI\", the redirect URI from "
                            "step 2 is missing. Add it exactly, press Save, then press Connect again.")
        hint.setWordWrap(True)
        waiting.addWidget(hint)
        self.waiting.hide()
        card.addWidget(self.waiting)

        self.form.addSpacing(8)
        for note in ("Requires Spotify Premium.",
                     "Your login is stored in Windows Credential Manager. Nothing leaves your PC except calls "
                     "to Spotify."):
            label = CaptionLabel(note)
            label.setWordWrap(True)
            self.form.addWidget(label)
        self.form.addStretch(1)
        self.timer = QTimer(self)
        self.timer.setSingleShot(True)
        self.timer.setInterval(300)
        self.timer.timeout.connect(lambda: self.check_requested.emit(self.client_id.text().strip()))
        self.verdict = None

    def _card(self, number, title, text):
        card = SimpleCardWidget()
        layout = QVBoxLayout(card)
        layout.setContentsMargins(20, 16, 20, 18)
        layout.setSpacing(10)
        layout.addWidget(StrongBodyLabel(f"{number}. {title}"))
        body = BodyLabel(text)
        body.setWordWrap(True)
        layout.addWidget(body)
        self.form.addWidget(card)
        return layout

    def _copy(self, text, name):
        QGuiApplication.clipboard().setText(text)
        InfoBar.success("", f"{name} copied.", duration=2000, position=InfoBarPosition.TOP, parent=self.window())

    def _changed(self, text):
        self.timer.stop()
        self.verdict = None
        client_id = text.strip()
        valid = bool(CLIENT_ID_PATTERN.fullmatch(client_id))
        self.connect_button.setEnabled(valid and not self.waiting.isVisible())
        if valid:
            self.set_check("checking")
            self.timer.start()
        else:
            self.set_check("format" if len(client_id) >= 32 else "")

    def set_check(self, state):
        texts = {"checking": "Checking with Spotify...", "good": "Spotify found your app. Press Connect.",
                 "bad": "Spotify doesn't know this Client ID. Copy it again from your app's Settings page.",
                 "format": "A Client ID is 32 letters and numbers."}
        colors = {"good": (QColor(15, 123, 15), QColor(108, 203, 95)),
                  "bad": (QColor(196, 43, 28), QColor(255, 153, 164)),
                  "format": (QColor(196, 43, 28), QColor(255, 153, 164))}
        self.check.setTextColor(*colors.get(state, (QColor(0, 0, 0, 158), QColor(255, 255, 255, 170))))
        self.check.setText(texts.get(state, ""))
        self.check.setVisible(state in texts)

    def checked(self, client_id, ok):
        if client_id != self.client_id.text().strip():
            return
        self.verdict = ok
        self.set_check("good" if ok else "bad" if ok is False else "")
        self.connect_button.setEnabled(ok is not False and not self.waiting.isVisible())

    def paste_from_clipboard(self):
        if not self.client_id.isEnabled() or self.verdict:
            return
        text = QGuiApplication.clipboard().text().strip()
        if CLIENT_ID_PATTERN.fullmatch(text) and text.lower() != self.client_id.text().strip().lower():
            self.client_id.setText(text)

    def _submit(self):
        client_id = self.client_id.text().strip()
        if not CLIENT_ID_PATTERN.fullmatch(client_id):
            self.set_check("format")
            return
        self.connect_requested.emit(client_id)

    def set_busy(self, busy):
        self.waiting.setVisible(busy)
        self.client_id.setEnabled(not busy)
        valid = bool(CLIENT_ID_PATTERN.fullmatch(self.client_id.text().strip()))
        self.connect_button.setEnabled(not busy and valid and self.verdict is not False)


class MenuButton(DropDownPushButton):
    build = None

    def _showMenu(self):
        if self.menu():
            self.menu().deleteLater()
            self.setMenu(None)
        menu = self.build() if self.build else None
        if menu:
            self.setMenu(menu)
            super()._showMenu()


class Sidebar(QWidget):
    def __init__(self, model, art):
        super().__init__()
        self.setMinimumWidth(QFontMetrics(getFont(13)).horizontalAdvance(SAMPLE_TEXT[:20]) + 100)
        layout = QVBoxLayout(self)
        layout.setContentsMargins(12, 4, 4, 12)
        layout.setSpacing(8)
        top = QHBoxLayout()
        top.setContentsMargins(4, 0, 0, 0)
        top.addWidget(StrongBodyLabel("Playlists"))
        top.addStretch(1)
        self.new = tip(TransparentToolButton(FluentIcon.ADD), "New playlist, merge or import")
        top.addWidget(self.new)
        self.filter = SearchLineEdit()
        self.filter.setPlaceholderText("Filter playlists")
        folders = QHBoxLayout()
        folders.setSpacing(0)
        self.folders = tip(TransparentPushButton(FluentIcon.FOLDER, "Folders"), "Open Spotify to make or change folders")
        help_icon = tip(IconWidget(HELP_GLYPH), FOLDERS_HELP, 0)
        help_icon.setFixedSize(16, 16)
        folders.addWidget(self.folders)
        folders.addSpacing(2)
        folders.addWidget(help_icon)
        folders.addStretch(1)
        self.view = SidebarView()
        self.view.setModel(model)
        self.view.setItemDelegate(SidebarDelegate(self.view, art))
        footer = QHBoxLayout()
        footer.setContentsMargins(6, 0, 0, 0)
        footer.setSpacing(10)
        person = IconWidget(FluentIcon.PEOPLE)
        person.setFixedSize(16, 16)
        self.account = ElidedLabel(13)
        self.settings = tip(TransparentToolButton(FluentIcon.SETTING), "Account and AI control")
        footer.addWidget(person)
        footer.addWidget(self.account, 1)
        footer.addWidget(self.settings)
        layout.addLayout(top)
        layout.addWidget(self.filter)
        layout.addLayout(folders)
        layout.addWidget(self.view, 1)
        layout.addWidget(HorizontalSeparator())
        layout.addLayout(footer)


class PlaylistPage(QWidget):
    def __init__(self, proxy):
        super().__init__()
        layout = QVBoxLayout(self)
        layout.setContentsMargins(16, 16, 16, 10)
        layout.setSpacing(12)

        header = QHBoxLayout()
        header.setSpacing(12)
        self.cover = ImageLabel()
        self.cover.setBorderRadius(6, 6, 6, 6)
        self.cover.setFixedSize(HEADER_COVER, HEADER_COVER)
        titles = QVBoxLayout()
        titles.setSpacing(2)
        self.name = ElidedLabel(20, QFont.Weight.DemiBold)
        self.meta = ElidedLabel(12, secondary=True)
        titles.addStretch(1)
        titles.addWidget(self.name)
        titles.addWidget(self.meta)
        titles.addStretch(1)
        self.open = PushButton("OPEN SPOTIFY")
        header.addWidget(self.cover)
        header.addLayout(titles, 1)
        header.addWidget(self.open, 0, Qt.AlignmentFlag.AlignVCenter)
        layout.addLayout(header)

        bar = QHBoxLayout()
        bar.setSpacing(8)
        self.first_row = bar
        self.play = PrimaryPushButton(PLAY_GLYPH, "Play")
        self.edit = PushButton("Edit details")
        self.duplicates = PushButton("Find duplicates")
        self.save_as = PushButton("Save as playlist")
        self.range = ComboBox()
        self.range.addItems([label for _, label in TOP_RANGES])
        self.more = tip(TransparentToolButton(FluentIcon.MORE), "More actions")
        for widget in (self.play, self.edit, self.duplicates, self.save_as, self.range, self.more):
            bar.addWidget(widget)
        bar.addStretch(1)
        self.filter = SearchLineEdit()
        self.filter.setPlaceholderText("Filter songs")
        self.filter.setMinimumWidth(100)
        self.filter.setMaximumWidth(220)
        self.sort = ComboBox()
        self.sort.addItems(["Custom order"] + [f"Sort by {field.lower()}" for field in SORT_FIELDS])
        self.direction = tip(TransparentToolButton(FluentIcon.UP), "Ascending")
        self.descending = False
        self.save_order = PrimaryPushButton("Save order")
        self.tools = [self.filter, self.sort, self.direction, self.save_order]
        for widget in self.tools:
            bar.addWidget(widget)
        self.second_row = QHBoxLayout()
        self.second_row.setSpacing(8)
        self.second_row.addStretch(1)
        rows = QVBoxLayout()
        rows.setContentsMargins(0, 0, 0, 0)
        rows.setSpacing(8)
        rows.addLayout(bar)
        rows.addLayout(self.second_row)
        self.commands = QWidget()
        self.commands.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Fixed)
        self.commands.setLayout(rows)
        layout.addWidget(self.commands)
        self.wrapped = False
        self.range.hide()
        self.direction.hide()
        self.save_order.hide()
        self.optional = [self.save_as, self.edit, self.duplicates]
        self.wanted = {widget: False for widget in self.optional}
        self.overflow = []

        self.body = QStackedWidget()
        self.table = SongTable()
        self.table.setModel(proxy)
        self.message_page = QWidget()
        message_layout = QVBoxLayout(self.message_page)
        message_layout.setContentsMargins(40, 0, 40, 0)
        self.message = BodyLabel()
        self.message.setWordWrap(True)
        self.message.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.message_button = PushButton("OPEN SPOTIFY")
        message_layout.addStretch(1)
        message_layout.addWidget(self.message)
        message_layout.addWidget(self.message_button, 0, Qt.AlignmentFlag.AlignHCenter)
        message_layout.addStretch(2)
        self.body.addWidget(self.table)
        self.body.addWidget(self.message_page)
        layout.addWidget(self.body, 1)

        bar = QHBoxLayout()
        bar.setContentsMargins(4, 0, 0, 0)
        bar.setSpacing(8)
        self.selection = ElidedLabel(12)
        self.copy_to = MenuButton("Add to")
        self.move_to = MenuButton("Move to")
        self.remove = PushButton("Remove")
        self.clear = tip(TransparentToolButton(FluentIcon.CLOSE), "Clear the selection")
        bar.addWidget(self.selection, 1)
        for widget in (self.copy_to, self.move_to, self.remove, self.clear):
            bar.addWidget(widget)
        self.selection_bar = QWidget()
        self.selection_bar.setLayout(bar)
        self.selection_bar.setFixedHeight(36)
        layout.addWidget(self.selection_bar)

    def set_header(self, name, meta):
        self.name.set_text(name)
        self.meta.set_text(meta)

    def fit_commands(self):
        spacing = self.first_row.spacing()

        def width(widgets):
            return sum((widget.minimumWidth() if widget is self.filter else widget.sizeHint().width()) + spacing
                       for widget in widgets if not widget.isHidden())

        lead, tools = width((self.play, self.range, self.more)), width(self.tools)
        margins = self.layout().contentsMargins().left() + self.layout().contentsMargins().right()
        selection = self.selection_bar.layout()
        needed = (self.selection.minimumWidth() + selection.contentsMargins().left()
                  + sum(widget.sizeHint().width() + selection.spacing()
                        for widget in (self.copy_to, self.move_to, self.remove, self.clear)))
        floor = max(lead, tools, needed) + margins
        if self.minimumWidth() != floor:
            self.setMinimumWidth(floor)
        room = self.width() - margins
        used = lead + tools
        if (used > room) != self.wrapped:
            self.wrap_tools(used > room)
        self.overflow = []
        for widget in self.optional:
            width = widget.sizeHint().width() + spacing
            fits = self.wanted[widget] and used + width <= room
            widget.setVisible(fits)
            if fits:
                used += width
            elif self.wanted[widget]:
                self.overflow.append(widget)

    def wrap_tools(self, wrap):
        self.wrapped = wrap
        for widget in self.tools:
            (self.first_row if wrap else self.second_row).removeWidget(widget)
        for position, widget in enumerate(self.tools):
            if wrap:
                self.second_row.insertWidget(position, widget)
            else:
                self.first_row.addWidget(widget)

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self.fit_commands()

    def set_cover(self, pixmap, icon=None):
        set_art(self.cover, pixmap, HEADER_COVER, icon or FluentIcon.MUSIC)

    def show_table(self):
        self.body.setCurrentWidget(self.table)

    def show_message(self, text, button=True):
        self.message.setText(text)
        self.message_button.setVisible(button)
        self.body.setCurrentWidget(self.message_page)

    def set_descending(self, descending):
        self.descending = descending
        self.direction.setIcon(FluentIcon.DOWN if descending else FluentIcon.UP)
        self.direction.setToolTip("Descending" if descending else "Ascending")


class SourcePane(QWidget):
    add_requested = Signal(list)
    failed = Signal(object)

    def __init__(self, model, proxy, art, api, jobs):
        super().__init__()
        self.model, self.proxy, self.api, self.jobs = model, proxy, api, jobs
        self.entries = []
        self.wanted = ("search", "")
        self.searching = True
        self.generation = 0
        self.query = ""
        self.setMinimumWidth(260)
        layout = QVBoxLayout(self)
        layout.setContentsMargins(0, 4, 0, 12)
        layout.setSpacing(8)
        top = QHBoxLayout()
        top.setSpacing(8)
        top.addWidget(BodyLabel("From"))
        self.picker = ComboBox()
        self.picker.setMaxVisibleItems(18)
        self.picker.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Fixed)
        top.addWidget(self.picker, 1)
        self.box = SearchLineEdit()
        self.hint = CaptionLabel()
        self.hint.setWordWrap(True)
        self.view = SourceView()
        self.view.setModel(proxy)
        self.delegate = SourceDelegate(self.view, art, model)
        self.view.setItemDelegate(self.delegate)
        self.add_button = PrimaryPushButton("Add")
        setCustomStyleSheet(self.add_button, HINT_BUTTON.format("0, 0, 0", 0.5), HINT_BUTTON.format("255, 255, 255", 0.55))
        layout.addLayout(top)
        layout.addWidget(self.box)
        layout.addWidget(self.hint)
        layout.addWidget(self.view, 1)
        layout.addWidget(self.add_button)
        self.timer = QTimer(self)
        self.timer.setSingleShot(True)
        self.timer.setInterval(300)
        self.timer.timeout.connect(self.start)
        self.box.textChanged.connect(self.typed)
        self.box.searchSignal.connect(lambda _: self.searching and self.start())
        self.view.verticalScrollBar().valueChanged.connect(lambda _: self.more())
        self.view.add_clicked.connect(self._add_row)
        self.add_button.clicked.connect(lambda: self.add_requested.emit(self.selected_songs()))
        self.set_mode(True)

    def current_key(self):
        data = self.picker.itemData(self.picker.currentIndex()) if self.picker.count() else None
        return tuple(data) if data else ("search", "")

    def set_entries(self, entries):
        if entries == self.entries:
            return False
        before = self.current_key() if self.entries else None
        self.entries = entries
        keys = [key for _, key in entries]
        self.picker.blockSignals(True)
        self.picker.clear()
        for label, key in entries:
            self.picker.addItem(label, userData=key)
        self.picker.setCurrentIndex(keys.index(self.wanted) if self.wanted in keys else 0)
        self.picker.blockSignals(False)
        return self.current_key() != before

    def select_key(self, key):
        self.wanted = tuple(key)
        keys = [k for _, k in self.entries]
        if self.wanted in keys:
            self.picker.setCurrentIndex(keys.index(self.wanted))

    def set_mode(self, searching):
        self.searching = searching
        self.generation += 1
        self.timer.stop()
        self.query = ""
        self.box.blockSignals(True)
        self.box.clear()
        self.box.blockSignals(False)
        self.proxy.set_query("")
        self.model.clear()
        self.box.setPlaceholderText("Search Spotify" if searching else "Filter")
        self.show_hint(SEARCH_HINT if searching else "")

    def show_hint(self, text):
        self.hint.setText(text)
        self.hint.setVisible(bool(text))

    def typed(self, text):
        if self.searching:
            self.timer.start()
        else:
            self.proxy.set_query(text)

    def start(self):
        self.timer.stop()
        query = self.box.text().strip()
        if query == self.query and self.model.songs:
            return
        self.query = query
        self.generation += 1
        self.model.clear()
        self.show_hint("" if query else SEARCH_HINT)
        if query:
            self.fetch(0)

    def fetch(self, offset):
        if offset in self.model.requested or offset >= SEARCH_LIMIT:
            return
        if self.model.total is not None and offset >= self.model.total:
            return
        self.model.requested.add(offset)
        self.model.reserve(offset + SEARCH_PAGE)
        generation, query = self.generation, self.query
        self.jobs.submit(lambda: self.api.search(query, offset),
                         lambda result: self._loaded(generation, offset, result),
                         lambda error: self._failed(generation, offset, error), priority=2)

    def _loaded(self, generation, offset, result):
        if generation != self.generation:
            return
        tracks = result.get("tracks") or {}
        songs = [song_from_item(track) for track in tracks.get("items") or [] if track]
        self.model.place(offset, songs, min(tracks.get("total") or 0, SEARCH_LIMIT))
        if not self.model.songs:
            self.show_hint("No songs found.")
        self.more()

    def _failed(self, generation, offset, error):
        if generation != self.generation:
            return
        self.model.place(offset, [], offset)
        if getattr(error, "status", 0) != 400:
            self.failed.emit(error)

    def more(self):
        count = self.model.rowCount()
        if not self.searching or not count or len(self.model.requested) * SEARCH_PAGE > count:
            return
        last = self.view.indexAt(self.view.viewport().rect().bottomLeft())
        last_row = last.row() if last.isValid() else count - 1
        if last_row >= count - SEARCH_PAGE:
            self.fetch(count)
            self.fetch(count + SEARCH_PAGE)

    def _add_row(self, row):
        song = self.model.songs[self.proxy.mapToSource(self.proxy.index(row, 0)).row()]
        if addable(song):
            self.add_requested.emit([song])

    def selected_rows(self):
        return sorted({self.proxy.mapToSource(index).row() for index in self.view.selectionModel().selectedIndexes()})

    def selected_songs(self):
        return [self.model.songs[row] for row in self.selected_rows() if addable(self.model.songs[row])]

    def center_row(self):
        index = self.view.indexAt(self.view.viewport().rect().center())
        return self.proxy.mapToSource(index).row() if index.isValid() else 0

    def focus(self):
        self.box.setFocus()
        self.box.selectAll()


class DetailsPane(QWidget):
    open_requested = Signal(str)

    def __init__(self):
        super().__init__()
        self.setMinimumWidth(260)
        self.link = ""
        scroll = ScrollArea(self)
        scroll.setWidgetResizable(True)
        outer = QVBoxLayout(self)
        outer.setContentsMargins(0, 0, 0, 0)
        outer.addWidget(scroll)
        content = QWidget()
        scroll.setWidget(content)
        scroll.enableTransparentBackground()
        column = QVBoxLayout(content)
        column.setContentsMargins(4, 8, 12, 12)
        column.setSpacing(4)
        self.empty = CaptionLabel()
        self.empty.setWordWrap(True)
        column.addWidget(self.empty)
        self.cover = ImageLabel()
        self.cover.setBorderRadius(4, 4, 4, 4)
        self.cover.setFixedSize(DETAIL_ART, DETAIL_ART)
        self.title = StrongBodyLabel()
        self.artists = BodyLabel()
        self.album = CaptionLabel()
        head = QHBoxLayout()
        head.setSpacing(12)
        names = QVBoxLayout()
        names.setSpacing(2)
        for label in (self.title, self.artists, self.album):
            label.setWordWrap(True)
            label.setTextInteractionFlags(Qt.TextInteractionFlag.TextSelectableByMouse)
            names.addWidget(label)
        names.addStretch(1)
        head.addWidget(self.cover, 0, Qt.AlignmentFlag.AlignTop)
        head.addLayout(names, 1)
        column.addLayout(head)
        column.addSpacing(8)
        self.places_title = CaptionLabel()
        column.addWidget(self.places_title)
        self.places = BodyLabel()
        self.places.setWordWrap(True)
        self.places.setTextFormat(Qt.TextFormat.RichText)
        self.places.setTextInteractionFlags(Qt.TextInteractionFlag.LinksAccessibleByMouse
                                            | Qt.TextInteractionFlag.LinksAccessibleByKeyboard)
        self.places.linkActivated.connect(self.open_requested.emit)
        column.addWidget(self.places)
        column.addSpacing(8)
        grid = QGridLayout()
        grid.setHorizontalSpacing(12)
        grid.setVerticalSpacing(4)
        grid.setColumnStretch(1, 1)
        self.facts = []
        for row in range(14):
            key, value = CaptionLabel(), BodyLabel()
            value.setWordWrap(True)
            value.setTextInteractionFlags(Qt.TextInteractionFlag.TextSelectableByMouse)
            grid.addWidget(key, row, 0, Qt.AlignmentFlag.AlignTop)
            grid.addWidget(value, row, 1)
            self.facts.append((key, value))
        column.addLayout(grid)
        column.addSpacing(12)
        self.copy = PushButton("Copy link")
        column.addWidget(self.copy, 0, Qt.AlignmentFlag.AlignLeft)
        column.addStretch(1)
        self.copy.clicked.connect(lambda: QGuiApplication.clipboard().setText(self.link))
        self.parts = [self.cover, self.title, self.artists, self.album, self.places_title, self.places, self.copy]
        self.show_empty()

    def _set_facts(self, facts):
        for i, (key, value) in enumerate(self.facts):
            visible = i < len(facts)
            key.setVisible(visible)
            value.setVisible(visible)
            if visible:
                key.setText(facts[i][0])
                value.setText(facts[i][1])

    def _set_places(self, places, note=""):
        color = themeColor().name()
        links = [f'<a href="{html.escape(pid)}" style="color:{color}; text-decoration:underline">'
                 f'{html.escape(name)}</a>' for pid, name in places[:PLACES_SHOWN]]
        extra = len(places) - PLACES_SHOWN
        text = ", ".join(links) + (f", and {extra} more" if extra > 0 else "")
        if note:
            text += ("<br>" if text else "") + html.escape(note)
        self.places.setText(text)

    def show_empty(self, text="Select a song to see its details."):
        self.empty.setText(text)
        self.empty.show()
        for widget in self.parts:
            widget.hide()
        self._set_facts([])
        self.places.clear()

    def present(self, title, subtitle, caption, facts, places_title="", places=(), note="", link="",
                copy_label="Copy link"):
        self.empty.hide()
        for label, text in ((self.title, title), (self.artists, subtitle), (self.album, caption)):
            label.setText(text)
            label.setVisible(bool(text))
        self._set_facts(facts)
        self.places_title.setText(places_title)
        self.places_title.setVisible(bool(places_title))
        self._set_places(list(places), note)
        self.places.setVisible(bool(places_title))
        self.link = link
        self.copy.setText(copy_label)
        self.copy.setVisible(bool(link))


class RightPanel(QWidget):
    def __init__(self, pane, details):
        super().__init__()
        self.pane, self.details = pane, details
        self.tab = "add"
        self.setMinimumWidth(286)
        layout = QVBoxLayout(self)
        layout.setContentsMargins(12, 12, 12, 12)
        layout.setSpacing(8)
        self.tabs = SegmentedWidget()
        self.tabs.addItem("add", "Add songs", lambda *_: self.set_tab("add"))
        self.tabs.addItem("details", "Details", lambda *_: self.set_tab("details"))
        self.stack = QStackedWidget()
        self.stack.addWidget(pane)
        self.stack.addWidget(details)
        layout.addWidget(self.tabs)
        layout.addWidget(self.stack, 1)
        self.set_tab("add")

    def set_tab(self, key):
        self.tab = key if key in ("add", "details") else "add"
        self.tabs.setCurrentItem(self.tab)
        self.stack.setCurrentWidget(self.pane if self.tab == "add" else self.details)

    def present(self, title, subtitle, caption, facts, pixmap=None, cover=True, places_title="", places=(),
                note="", link="", copy_label="Copy link", icon=None):
        self.details.present(title, subtitle, caption, facts, places_title, places, note, link, copy_label)
        self.details.cover.setVisible(cover)
        if cover:
            self.set_cover(pixmap, icon)

    def show_empty(self, text="Select a song to see its details."):
        self.details.show_empty(text)

    def set_cover(self, pixmap, icon=None):
        set_art(self.details.cover, pixmap, DETAIL_ART, icon or FluentIcon.MUSIC)


class PlayerBar(QWidget):
    def __init__(self):
        super().__init__()
        self.setFixedHeight(PLAYER_HEIGHT)
        seek = QHBoxLayout()
        seek.setSpacing(10)
        width = QFontMetrics(getFont(12)).horizontalAdvance("00:00:00") + 6
        self.elapsed, self.length = CaptionLabel("0:00"), CaptionLabel("0:00")
        for label in (self.elapsed, self.length):
            label.setFixedWidth(width)
        self.elapsed.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        self.seek = PlayerSlider()
        self.seek.valueChanged.connect(lambda value: self.seek.dragging and self.elapsed.setText(format_length(value)))
        seek.addWidget(self.elapsed)
        seek.addWidget(self.seek, 1)
        seek.addWidget(self.length)

        row = QHBoxLayout(self)
        row.setContentsMargins(16, 8, 16, 8)
        row.setSpacing(16)
        left = QWidget()
        left.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Preferred)
        info = QHBoxLayout(left)
        info.setContentsMargins(0, 0, 0, 0)
        info.setSpacing(12)
        self.cover = ImageLabel()
        self.cover.setBorderRadius(4, 4, 4, 4)
        self.cover.setFixedSize(PLAYER_ART, PLAYER_ART)
        box = QWidget()
        box.setMaximumWidth(300)
        names = QVBoxLayout(box)
        names.setContentsMargins(0, 0, 0, 0)
        names.setSpacing(0)
        self.title = ElidedLabel(14, QFont.Weight.DemiBold)
        self.artist = ElidedLabel(12, secondary=True)
        names.addStretch(1)
        names.addWidget(self.title)
        names.addWidget(self.artist)
        names.addStretch(1)
        self.like = state_button(HEART_GLYPH, "Save to Liked Songs", dot=False)
        self.add = tip(TransparentToolButton(ADD_GLYPH), "Add to playlist")
        info.addWidget(self.cover)
        info.addWidget(box, 1)
        info.addWidget(self.like)
        info.addWidget(self.add)
        info.addStretch(1)

        controls = QHBoxLayout()
        controls.setSpacing(8)
        controls.addStretch(1)
        self.shuffle = state_button(SHUFFLE_GLYPH, "Shuffle")
        self.previous = tip(TransparentToolButton(PREVIOUS_GLYPH), "Previous")
        self.play = tip(PrimaryToolButton(PLAY_GLYPH), "Play")
        self.play.setFixedSize(40, 40)
        setCustomStyleSheet(self.play, PLAY_BUTTON, PLAY_BUTTON)
        self.next = tip(TransparentToolButton(NEXT_GLYPH), "Next")
        self.repeat = state_button(REPEAT_GLYPH, "Repeat")
        for widget in (self.shuffle, self.previous, self.play, self.next, self.repeat):
            controls.addWidget(widget)
        controls.addStretch(1)
        center = QWidget()
        center.setMinimumWidth(260)
        center.setMaximumWidth(PLAYER_CENTER)
        column = QVBoxLayout(center)
        column.setContentsMargins(0, 0, 0, 0)
        column.setSpacing(0)
        column.addLayout(controls)
        column.addLayout(seek)

        right = QWidget()
        right.setSizePolicy(QSizePolicy.Policy.Ignored, QSizePolicy.Policy.Preferred)
        self.tools = right
        self.device_text = "Spotify"
        tools = QHBoxLayout(right)
        tools.setContentsMargins(0, 0, 0, 0)
        tools.setSpacing(4)
        self.device = tip(TransparentPushButton(SPEAKER_GLYPH, "Spotify"), "Choose where Spotify plays")
        self.mute = tip(TransparentToolButton(VOLUME_GLYPHS[3]), "Mute")
        self.volume = PlayerSlider(wheel=True)
        self.volume.setRange(0, 100)
        self.volume.setFixedWidth(100)
        tools.addStretch(1)
        tools.addWidget(self.device)
        tools.addWidget(self.mute)
        tools.addWidget(self.volume)

        row.addWidget(left, 3)
        row.addWidget(center, 4)
        row.addWidget(right, 3)
        self.show_view(None)

    def show_view(self, view):
        if view is None:
            self.title.set_text("Nothing playing")
            self.artist.set_text("Double-click a song to start playing.")
            self.set_cover(None)
            self.set_progress(0, 0)
            self.play.setIcon(PLAY_GLYPH)
            self.set_liked(False)
            self.shuffle.set_on(False)
            self.repeat.set_on(False, REPEAT_GLYPH)
            for widget in (self.like, self.add, self.shuffle, self.previous, self.play, self.next, self.repeat,
                           self.seek, self.mute, self.volume):
                widget.setEnabled(False)
            self.set_device("Spotify")
            return
        blocked, playing, repeat = view["disallows"], view["playing"], view["repeat"]
        self.title.set_text(view["title"], view["link"])
        self.artist.set_text(view["subtitle"])
        self.play.setIcon(PAUSE_GLYPH if playing else PLAY_GLYPH)
        self.play.setToolTip("Pause" if playing else "Play")
        self.play.setEnabled(not blocked.get("pausing" if playing else "resuming"))
        self.previous.setEnabled(not blocked.get("skipping_prev"))
        self.next.setEnabled(not blocked.get("skipping_next"))
        self.shuffle.setEnabled(not blocked.get("toggling_shuffle"))
        self.shuffle.set_on(view["shuffle"], text="Shuffle is on" if view["shuffle"] else "Shuffle")
        self.repeat.setEnabled(not (blocked.get("toggling_repeat_context") and blocked.get("toggling_repeat_track")))
        self.repeat.set_on(repeat != "off", REPEAT_ONE_GLYPH if repeat == "track" else REPEAT_GLYPH,
                           {"context": "Repeat is on", "track": "Repeating this song"}.get(repeat, "Repeat"))
        self.seek.setEnabled(view["duration"] > 0 and not blocked.get("seeking"))
        self.set_progress(view["progress"], view["duration"])
        self.like.setEnabled(view["can_save"])
        self.add.setEnabled(view["can_save"])
        self.set_liked(view["liked"])
        name = view["device"]
        self.set_device(f"Spotify on {name}")
        volume = view["volume"]
        self.mute.setEnabled(volume is not None)
        self.volume.setEnabled(volume is not None)
        if volume is not None:
            self.set_volume(volume)

    def set_device(self, text):
        self.device_text = text
        self.fit_device()

    def fit_device(self):
        self.volume.setFixedWidth(100 if self.tools.width() >= 320 else 72)
        metrics = self.device.fontMetrics()
        chrome = self.device.sizeHint().width() - metrics.horizontalAdvance(self.device.text())
        room = self.tools.width() - self.mute.sizeHint().width() - self.volume.width() - 8 - chrome
        text = metrics.elidedText(self.device_text, Qt.TextElideMode.ElideRight, max(room, 1))
        if metrics.horizontalAdvance(text) < metrics.horizontalAdvance("Spotify"):
            text = "Spotify"
        self.device.setText(text)
        hint = "Choose where Spotify plays"
        self.device.setToolTip(hint if text == self.device_text else f"{self.device_text}. {hint}.")

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self.fit_device()

    def set_progress(self, progress, duration):
        if self.seek.dragging:
            return
        progress = max(0, min(progress, duration))
        self.seek.setRange(0, max(1, duration))
        self.seek.setValue(progress)
        self.elapsed.setText(format_length(progress))
        self.length.setText(format_length(duration))

    def set_liked(self, liked):
        self.like.set_on(bool(liked), HEART_FILL_GLYPH if liked else HEART_GLYPH,
                         "Remove from Liked Songs" if liked else "Save to Liked Songs")

    def set_volume(self, volume):
        if not self.volume.dragging:
            self.volume.setValue(volume)
        self.mute.setIcon(VOLUME_GLYPHS[0 if volume <= 0 else 1 if volume < 34 else 2 if volume < 67 else 3])
        self.mute.setToolTip("Unmute" if volume <= 0 else "Mute")

    def set_cover(self, pixmap):
        set_art(self.cover, pixmap, PLAYER_ART, FluentIcon.MUSIC)


class Dialog(MessageBoxBase):
    def __init__(self, title, parent, yes="OK", cancel="Cancel"):
        super().__init__(parent)
        self.viewLayout.addWidget(SubtitleLabel(title))
        self.yesButton.setText(yes)
        self.cancelButton.setText(cancel)
        self.widget.setMinimumWidth(460)

    def text(self, text):
        label = BodyLabel(text)
        label.setWordWrap(True)
        self.viewLayout.addWidget(label)
        return label

    def row(self, label, widget):
        line = QHBoxLayout()
        line.addWidget(BodyLabel(label))
        line.addStretch(1)
        line.addWidget(widget)
        self.viewLayout.addLayout(line)
        return widget

    def scroll(self, height=320):
        area = ScrollArea()
        area.setWidgetResizable(True)
        area.setMinimumHeight(min(height, 200))
        area.setMaximumHeight(height)
        content = QWidget()
        layout = QVBoxLayout(content)
        layout.setContentsMargins(0, 0, 12, 0)
        layout.setSpacing(10)
        area.setWidget(content)
        area.enableTransparentBackground()
        self.viewLayout.addWidget(area)
        return layout


def ask(parent, title, text, buttons):
    dialog = Dialog(title, parent, buttons[0])
    dialog.text(text)
    dialog.choice = 0
    for number, label in enumerate(buttons[1:], 1):
        button = PushButton(label)
        button.clicked.connect(lambda _=False, n=number: (setattr(dialog, "choice", n), dialog.accept()))
        dialog.buttonLayout.insertWidget(number, button, 1, Qt.AlignmentFlag.AlignVCenter)
    return dialog.choice if dialog.exec() else None


class DetailsDialog(Dialog):
    def __init__(self, title, values, parent, yes="Save", full=True):
        super().__init__(title, parent, yes)
        self.name = LineEdit()
        self.name.setPlaceholderText("Name")
        self.name.setText(values.get("name", ""))
        self.name.textChanged.connect(lambda text: self.yesButton.setEnabled(bool(text.strip())))
        self.yesButton.setEnabled(bool(self.name.text().strip()))
        self.viewLayout.addWidget(self.name)
        self.full = full
        if full:
            self.description = PlainTextEdit()
            self.description.setPlaceholderText("Description (optional)")
            self.description.setPlainText(values.get("description", ""))
            self.description.setFixedHeight(90)
            self.viewLayout.addWidget(self.description)
            self.public = self.row("Public", SwitchButton())
            self.public.setChecked(values.get("public", False))
            self.collaborative = self.row("Collaborative", SwitchButton())
            self.collaborative.setChecked(values.get("collaborative", False))
            self.collaborative.checkedChanged.connect(self._sync)
            caption = CaptionLabel("Collaborative playlists are always private. People you share it with can add "
                                   "and remove songs.")
            caption.setWordWrap(True)
            self.viewLayout.addWidget(caption)
            self._sync(self.collaborative.isChecked())
        self.name.setFocus()

    def _sync(self, collaborative):
        if collaborative:
            self.public.setChecked(False)
        self.public.setEnabled(not collaborative)

    def values(self):
        result = {"name": self.name.text().strip()}
        if self.full:
            result.update(description=self.description.toPlainText().strip()[:300], public=self.public.isChecked(),
                          collaborative=self.collaborative.isChecked())
        return result


class DuplicatesDialog(Dialog):
    def __init__(self, groups, songs, parent):
        super().__init__("Find duplicates", parent, "Remove duplicates")
        extra = sum(len(group) - 1 for group in groups)
        verb = "appears" if len(groups) == 1 else "appear"
        copies = "extra copy" if extra == 1 else "extra copies"
        self.text(f"{plural(len(groups), 'song')} {verb} more than once, with {extra} {copies}. Choose which "
                  f"copy to keep. The rest are removed.")
        layout = self.scroll(360)
        self.groups, self.choices = groups, []
        for group in groups:
            first = songs[group[0]]
            layout.addWidget(StrongBodyLabel(f"{first['name']}, {', '.join(first['artists'])}"))
            combo = ComboBox()
            for row in group:
                song = songs[row]
                added = format_added(song["added_at"]) or "unknown date"
                combo.addItem(f"Keep #{row + 1}, added {added}, {song['album']}")
            layout.addWidget(combo)
            self.choices.append(combo)
        layout.addStretch(1)

    def rows(self):
        drop = []
        for group, combo in zip(self.groups, self.choices):
            keep = group[combo.currentIndex()]
            drop += [row for row in group if row != keep]
        return sorted(drop)


class PickList(QWidget):
    changed = Signal()

    def __init__(self, playlists, checked=(), height=280):
        super().__init__()
        self.playlists = playlists
        layout = QVBoxLayout(self)
        layout.setContentsMargins(0, 0, 0, 0)
        layout.setSpacing(6)
        self.filter = SearchLineEdit()
        self.filter.setPlaceholderText("Filter playlists")
        self.list = ListWidget()
        self.list.setFixedHeight(height)
        for playlist in playlists:
            item = QListWidgetItem(f"{playlist['name']} ({plural(playlist['total'], 'song')})")
            item.setFlags(item.flags() | Qt.ItemFlag.ItemIsUserCheckable)
            item.setCheckState(Qt.CheckState.Checked if playlist["id"] in checked else Qt.CheckState.Unchecked)
            self.list.addItem(item)
        layout.addWidget(self.filter)
        layout.addWidget(self.list)
        self.filter.textChanged.connect(self._filter)
        self.list.itemChanged.connect(lambda _: self.changed.emit())

    def _filter(self, text):
        query = text.strip().casefold()
        for i, playlist in enumerate(self.playlists):
            self.list.item(i).setHidden(bool(query) and query not in playlist["name"].casefold())

    def chosen(self):
        return [p for i, p in enumerate(self.playlists)
                if self.list.item(i).checkState() == Qt.CheckState.Checked]


class MergeDialog(Dialog):
    def __init__(self, playlists, parent, checked=()):
        super().__init__("Merge playlists", parent, "Merge")
        self.name = LineEdit()
        self.name.setPlaceholderText("Name of the new playlist")
        self.viewLayout.addWidget(self.name)
        self.pick = PickList(playlists, checked)
        self.viewLayout.addWidget(self.pick)
        self.skip = CheckBox("Skip duplicates")
        self.skip.setChecked(True)
        self.viewLayout.addWidget(self.skip)
        self.name.textChanged.connect(self._sync)
        self.pick.changed.connect(self._sync)
        self._sync()

    def chosen(self):
        return self.pick.chosen()

    def _sync(self, *_):
        self.yesButton.setEnabled(len(self.chosen()) >= 2 and bool(self.name.text().strip()))


class TargetsDialog(Dialog):
    def __init__(self, playlists, count, parent):
        super().__init__("Add to playlists", parent, "Add")
        self.text("Choose where to add this song." if count == 1 else f"Choose where to add these {count} songs.")
        self.pick = PickList(playlists)
        self.viewLayout.addWidget(self.pick)
        self.skip = CheckBox("Skip songs a playlist already has")
        self.skip.setChecked(True)
        self.viewLayout.addWidget(self.skip)
        self.pick.changed.connect(self._sync)
        self._sync()

    def _sync(self):
        count = len(self.pick.chosen())
        self.yesButton.setEnabled(bool(count))
        self.yesButton.setText(f"Add to {plural(count, 'playlist')}" if count else "Add")


class SplitDialog(Dialog):
    def __init__(self, playlist, parent):
        super().__init__("Split playlist", parent, "Split")
        self.playlist = playlist
        self.size = self.row("Songs per playlist", SpinBox())
        self.size.setRange(1, max(1, playlist["total"] - 1))
        self.size.setValue(max(1, min(50, playlist["total"] // 2)))
        self.note = CaptionLabel()
        self.note.setWordWrap(True)
        self.viewLayout.addWidget(self.note)
        self.size.valueChanged.connect(self._sync)
        self._sync()

    def _sync(self, *_):
        count = math.ceil(self.playlist["total"] / self.size.value())
        self.note.setText(f"Creates {plural(count, 'playlist')} named \"{self.playlist['name']} (1)\", "
                          f"\"{self.playlist['name']} (2)\" and so on, with the same privacy.")


class PasteDialog(Dialog):
    def __init__(self, parent):
        super().__init__("Import a list of songs", parent, "Find songs")
        self.name = LineEdit()
        self.name.setPlaceholderText("Name of the new playlist")
        self.viewLayout.addWidget(self.name)
        self.lines = PlainTextEdit()
        self.lines.setPlaceholderText("One song per line, like:\nArtist - Title")
        self.lines.setFixedHeight(260)
        self.viewLayout.addWidget(self.lines)
        self.name.textChanged.connect(self._sync)
        self.lines.textChanged.connect(self._sync)
        self._sync()

    def entries(self):
        return [entry for entry in map(parse_line, self.lines.toPlainText().splitlines()) if entry]

    def _sync(self, *_):
        self.yesButton.setEnabled(bool(self.name.text().strip()) and bool(self.entries()))


class ReviewDialog(Dialog):
    def __init__(self, unsure, parent):
        super().__init__("Check these songs", parent, "Create playlist")
        self.text(f"{plural(len(unsure), 'line')} didn't match exactly. Pick the right song or skip it.")
        layout = self.scroll(380)
        self.unsure, self.choices = unsure, []
        for _, line, candidates in unsure:
            layout.addWidget(StrongBodyLabel(line))
            combo = ComboBox()
            combo.addItem("Skip")
            for song in candidates:
                combo.addItem(f"{song['name']}, {', '.join(song['artists'])} ({song['album']})")
            combo.setCurrentIndex(1 if candidates else 0)
            layout.addWidget(combo)
            self.choices.append(combo)
        layout.addStretch(1)

    def resolved(self):
        result = {}
        for (index, _, candidates), combo in zip(self.unsure, self.choices):
            if combo.currentIndex() > 0:
                result[index] = candidates[combo.currentIndex() - 1]["uri"]
        return result


class LibraryDialog(Dialog):
    def __init__(self, key, name, parent):
        super().__init__("Save as playlist", parent, "Create playlist")
        self.name = LineEdit()
        self.name.setText(name)
        self.viewLayout.addWidget(self.name)
        self.newest = None
        if key == LIKED:
            self.only = CheckBox("Only the newest songs")
            self.newest = SpinBox()
            self.newest.setRange(1, 10000)
            self.newest.setValue(100)
            line = QHBoxLayout()
            line.addWidget(self.only)
            line.addStretch(1)
            line.addWidget(self.newest)
            self.viewLayout.addLayout(line)
            self.newest.setEnabled(False)
            self.only.stateChanged.connect(lambda _: self.newest.setEnabled(self.only.isChecked()))
        elif key == RECENT:
            self.text("Spotify only shares your last 50 plays. Songs played more than once are added once.")
        self.name.textChanged.connect(lambda text: self.yesButton.setEnabled(bool(text.strip())))

    def limit(self):
        return self.newest.value() if self.newest and self.only.isChecked() else None


def cover_font(index, size):
    _, family, weight = COVER_FONTS[index]
    font = QFont(family)
    font.setWeight(QFont.Weight(weight))
    font.setPixelSize(max(8, int(size)))
    return font


def photo_scale(photo, zoom):
    return COVER_SIZE / max(1, min(photo.width(), photo.height())) * zoom / 100


def clamp_pan(photo, zoom, pan):
    scale = photo_scale(photo, zoom)
    spare_x = max(0.0, (photo.width() * scale - COVER_SIZE) / 2)
    spare_y = max(0.0, (photo.height() * scale - COVER_SIZE) / 2)
    return QPointF(max(-spare_x, min(spare_x, pan.x())), max(-spare_y, min(spare_y, pan.y())))


def draw_cover_shape(painter, shape, color):
    side = COVER_SIZE
    fill, line = QColor(color), QColor(color)
    fill.setAlpha(70)
    line.setAlpha(130)
    painter.save()
    painter.setPen(Qt.PenStyle.NoPen)
    painter.setBrush(Qt.BrushStyle.NoBrush)
    if shape == "Circle":
        painter.setBrush(fill)
        painter.drawEllipse(QPointF(side * 0.72, side * 0.28), side * 0.22, side * 0.22)
    elif shape == "Ring":
        painter.setPen(QPen(line, 16))
        painter.drawEllipse(QPointF(side * 0.66, side * 0.36), side * 0.26, side * 0.26)
    elif shape == "Arch":
        painter.setBrush(fill)
        painter.drawEllipse(QPointF(side / 2, side), side * 0.4, side * 0.4)
    elif shape == "Stripes":
        fill.setAlpha(42)
        painter.setBrush(fill)
        for start in range(0, side * 2, 110):
            painter.drawPolygon(QPolygonF([QPointF(start, 0), QPointF(start + 44, 0),
                                           QPointF(start + 44 - side, side), QPointF(start - side, side)]))
    elif shape == "Dots":
        painter.setBrush(fill)
        for x in range(side // 2 + 40, side, 56):
            for y in range(40, side // 2, 56):
                painter.drawEllipse(QPointF(x, y), 7, 7)
    elif shape == "Waves":
        painter.setPen(QPen(line, 10, Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
        for row in range(3):
            path = QPainterPath()
            base = side * (0.14 + row * 0.08)
            path.moveTo(-20, base)
            for x in range(-20, side + 40, 16):
                path.lineTo(x, base + math.sin(x / 46) * 14)
            painter.drawPath(path)
    elif shape == "Frame":
        painter.setPen(QPen(line, 6))
        painter.drawRect(QRectF(30, 30, side - 60, side - 60))
    painter.restore()


def render_cover(state, pixels=COVER_SIZE):
    image = QImage(pixels, pixels, QImage.Format.Format_RGB32)
    image.fill(QColor(0, 0, 0))
    painter = QPainter(image)
    painter.setRenderHints(QPainter.RenderHint.Antialiasing | QPainter.RenderHint.SmoothPixmapTransform
                           | QPainter.RenderHint.TextAntialiasing)
    painter.scale(pixels / COVER_SIZE, pixels / COVER_SIZE)
    full = QRectF(0, 0, COVER_SIZE, COVER_SIZE)
    kind, colors = state["background"]
    if kind == "gradient":
        gradient = QLinearGradient(0, 0, COVER_SIZE, COVER_SIZE)
        gradient.setColorAt(0, QColor(colors[0]))
        gradient.setColorAt(1, QColor(colors[1]))
        painter.fillRect(full, gradient)
    else:
        painter.fillRect(full, QColor(colors[0]))
    photo = state.get("photo")
    if photo is not None:
        scale = photo_scale(photo, state["zoom"])
        width, height = photo.width() * scale, photo.height() * scale
        pan = state["pan"]
        painter.drawImage(QRectF((COVER_SIZE - width) / 2 + pan.x(), (COVER_SIZE - height) / 2 + pan.y(),
                                 width, height), photo)
        if state["darken"]:
            painter.fillRect(full, QColor(0, 0, 0, round(state["darken"] * 2.2)))
    draw_cover_shape(painter, state["shape"], state["color"])
    text = state["text"].strip()
    if text:
        flags = (COVER_ALIGN[state["align"]].value | COVER_VALIGN[state["valign"]].value
                 | Qt.TextFlag.TextWordWrap.value)
        box = QRectF(48, 48, COVER_SIZE - 96, COVER_SIZE - 96)
        size = state["size"]
        while True:
            painter.setFont(cover_font(state["font"], size))
            used = painter.boundingRect(box, flags, text)
            if size <= 24 or (used.width() <= box.width() + 1 and used.height() <= box.height() + 1):
                break
            size -= 4
        if photo is not None:
            painter.setPen(QColor(0, 0, 0, 120))
            painter.drawText(box.translated(0, 3), flags, text)
        painter.setPen(QColor(state["color"]))
        painter.drawText(box, flags, text)
    painter.end()
    return image


class Swatch(QWidget):
    clicked = Signal()

    def __init__(self, paint, text, size=36):
        super().__init__()
        self.paint_fill = paint
        self.selected = self.hovered = False
        self.setFixedSize(size, size)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        tip(self, text)

    def set_selected(self, selected):
        if selected != self.selected:
            self.selected = selected
            self.update()

    def enterEvent(self, event):
        self.hovered = True
        self.update()

    def leaveEvent(self, event):
        self.hovered = False
        self.update()

    def mouseReleaseEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton and self.rect().contains(event.position().toPoint()):
            self.clicked.emit()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHints(QPainter.RenderHint.Antialiasing | QPainter.RenderHint.SmoothPixmapTransform)
        inner = QRectF(self.rect()).adjusted(4, 4, -4, -4)
        path = QPainterPath()
        path.addRoundedRect(inner, 4, 4)
        painter.save()
        painter.setClipPath(path)
        self.paint_fill(painter, inner)
        painter.restore()
        edge = text_color()
        edge.setAlpha(120 if self.hovered else 50)
        painter.setPen(QPen(edge, 1))
        painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.drawRoundedRect(inner, 4, 4)
        if self.selected:
            painter.setPen(QPen(themeColor(), 2))
            painter.drawRoundedRect(QRectF(self.rect()).adjusted(1, 1, -1, -1), 6, 6)


class CoverPreview(QWidget):
    dragged = Signal(QPointF)

    def __init__(self, side=300):
        super().__init__()
        self.setFixedSize(side, side)
        self.image = QImage()
        self.draggable = False
        self.last = None

    def set_image(self, image):
        self.image = image
        self.update()

    def set_draggable(self, draggable):
        self.draggable = draggable
        self.setCursor(Qt.CursorShape.OpenHandCursor if draggable else Qt.CursorShape.ArrowCursor)

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHints(QPainter.RenderHint.Antialiasing | QPainter.RenderHint.SmoothPixmapTransform)
        path = QPainterPath()
        path.addRoundedRect(QRectF(self.rect()), 8, 8)
        painter.setClipPath(path)
        painter.drawImage(QRectF(self.rect()), self.image)

    def mousePressEvent(self, event):
        if self.draggable and event.button() == Qt.MouseButton.LeftButton:
            self.last = event.position()
            self.setCursor(Qt.CursorShape.ClosedHandCursor)

    def mouseMoveEvent(self, event):
        if self.last is not None:
            delta = event.position() - self.last
            self.last = event.position()
            self.dragged.emit(QPointF(delta.x(), delta.y()) * (COVER_SIZE / self.width()))

    def mouseReleaseEvent(self, event):
        self.last = None
        self.set_draggable(self.draggable)


class CoverEditor(Dialog):
    def __init__(self, name, parent):
        super().__init__("Make a cover", parent, "Save cover")
        self.widget.setMinimumWidth(800)
        self.state = dict(COVER_TEMPLATES[1], text=name, photo=None, zoom=100, pan=QPointF(0, 0), darken=30)
        self.swatches = []
        body = QHBoxLayout()
        body.setSpacing(24)
        left = QVBoxLayout()
        left.setSpacing(8)
        self.preview = CoverPreview()
        self.preview.dragged.connect(self.pan_by)
        self.drag_hint = CaptionLabel("Drag the photo to move it.")
        left.addWidget(self.preview)
        left.addWidget(self.drag_hint)
        left.addStretch(1)
        right = QVBoxLayout()
        right.setSpacing(12)
        self.tabs = SegmentedWidget()
        self.pages = QStackedWidget()
        for key, label, page in (("templates", "Templates", self._templates()),
                                 ("background", "Background", self._background()),
                                 ("text", "Text", self._text()), ("shapes", "Shapes", self._shapes())):
            self.pages.addWidget(page)
            self.tabs.addItem(key, label, lambda *_, p=page: self.pages.setCurrentWidget(p))
        self.tabs.setCurrentItem("templates")
        right.addWidget(self.tabs)
        right.addWidget(self.pages, 1)
        body.addLayout(left)
        body.addLayout(right, 1)
        self.viewLayout.addLayout(body)
        self.refresh()

    def _page(self):
        page = QWidget()
        layout = QVBoxLayout(page)
        layout.setContentsMargins(0, 4, 0, 0)
        layout.setSpacing(8)
        return page, layout

    def _grid(self, layout, items, columns):
        grid = QGridLayout()
        grid.setSpacing(4)
        for i, swatch in enumerate(items):
            grid.addWidget(swatch, i // columns, i % columns)
        grid.setColumnStretch(columns, 1)
        layout.addLayout(grid)

    def _swatch(self, paint, text, size, selected, apply):
        swatch = Swatch(paint, text, size)
        swatch.clicked.connect(lambda: (apply(), self.refresh()))
        self.swatches.append((swatch, selected))
        return swatch

    def _templates(self):
        page, layout = self._page()
        layout.addWidget(CaptionLabel("Start from a design, then change anything you like."))
        tiles = []
        for number, template in enumerate(COVER_TEMPLATES, 1):
            image = render_cover(dict(template, text="Aa", photo=None, zoom=100, pan=QPointF(), darken=0), 144)
            tiles.append(self._swatch(lambda painter, rect, image=image: painter.drawImage(rect, image),
                                      f"Design {number}", 80,
                                      lambda t=template: all(self.state[k] == v for k, v in t.items()),
                                      lambda t=template: self.state.update(t)))
        self._grid(layout, tiles, 4)
        layout.addStretch(1)
        return page

    def _background(self):
        page, layout = self._page()
        layout.addWidget(CaptionLabel("Colors"))
        solids = [self._swatch(lambda painter, rect, c=color: painter.fillRect(rect, QColor(c)), "Color", 36,
                               lambda c=color: self.state["background"] == ("solid", (c,)),
                               lambda c=color: self.state.update(background=("solid", (c,))))
                  for color in COVER_COLORS]
        self._grid(layout, solids, 10)
        layout.addWidget(CaptionLabel("Gradients"))
        blends = []
        for pair in COVER_GRADIENTS:
            def paint(painter, rect, pair=pair):
                gradient = QLinearGradient(rect.topLeft(), rect.bottomRight())
                gradient.setColorAt(0, QColor(pair[0]))
                gradient.setColorAt(1, QColor(pair[1]))
                painter.fillRect(rect, gradient)
            blends.append(self._swatch(paint, "Gradient", 36,
                                       lambda pair=pair: self.state["background"] == ("gradient", pair),
                                       lambda pair=pair: self.state.update(background=("gradient", pair))))
        self._grid(layout, blends, 10)
        layout.addSpacing(4)
        layout.addWidget(CaptionLabel("Photo"))
        row = QHBoxLayout()
        row.setSpacing(8)
        choose = PushButton("Use a photo...")
        choose.clicked.connect(self.pick_photo)
        self.remove_photo = PushButton("Remove photo")
        self.remove_photo.clicked.connect(lambda: (self.state.update(photo=None), self.refresh()))
        row.addWidget(choose)
        row.addWidget(self.remove_photo)
        row.addStretch(1)
        layout.addLayout(row)
        self.zoom = self._slider(layout, "Zoom", 100, 300, "zoom")
        self.darken = self._slider(layout, "Darken", 0, 80, "darken")
        layout.addStretch(1)
        return page

    def _slider(self, layout, label, low, high, key):
        row = QHBoxLayout()
        row.setSpacing(12)
        name = BodyLabel(label)
        name.setFixedWidth(60)
        slider = Slider(Qt.Orientation.Horizontal)
        slider.setRange(low, high)
        slider.setValue(self.state[key])
        slider.valueChanged.connect(lambda value: self.set_value(key, value))
        row.addWidget(name)
        row.addWidget(slider, 1)
        layout.addLayout(row)
        return slider

    def _text(self):
        page, layout = self._page()
        self.text_box = LineEdit()
        self.text_box.setPlaceholderText("Cover text, or leave empty")
        self.text_box.setText(self.state["text"])
        self.text_box.textChanged.connect(lambda text: self.set_value("text", text))
        layout.addWidget(self.text_box)
        row = QHBoxLayout()
        row.setSpacing(12)
        name = BodyLabel("Style")
        name.setFixedWidth(60)
        self.font_box = ComboBox()
        self.font_box.addItems([label for label, _, _ in COVER_FONTS])
        self.font_box.currentIndexChanged.connect(lambda index: self.set_value("font", index))
        row.addWidget(name)
        row.addWidget(self.font_box, 1)
        layout.addLayout(row)
        self.size_slider = self._slider(layout, "Size", 40, 160, "size")
        layout.addWidget(CaptionLabel("Color"))
        inks = [self._swatch(lambda painter, rect, c=color: painter.fillRect(rect, QColor(c)), "Text color", 36,
                             lambda c=color: self.state["color"] == c,
                             lambda c=color: self.state.update(color=c))
                for color in COVER_INKS]
        self._grid(layout, inks, 10)
        layout.addWidget(CaptionLabel("Position"))
        self.valign = SegmentedWidget()
        for key in ("top", "middle", "bottom"):
            self.valign.addItem(key, key.capitalize(), lambda *_, k=key: self.set_value("valign", k))
        layout.addWidget(self.valign)
        layout.addWidget(CaptionLabel("Alignment"))
        self.align = SegmentedWidget()
        for key in ("left", "center", "right"):
            self.align.addItem(key, key.capitalize(), lambda *_, k=key: self.set_value("align", k))
        layout.addWidget(self.align)
        layout.addStretch(1)
        return page

    def _shapes(self):
        page, layout = self._page()
        layout.addWidget(CaptionLabel("Shapes use the text color."))
        self.shape_tiles = []
        for shape in COVER_SHAPES:
            tile = self._swatch(lambda painter, rect, s=shape: painter.drawImage(rect, self.shape_image(s)), shape, 64,
                                lambda s=shape: self.state["shape"] == s,
                                lambda s=shape: self.state.update(shape=s))
            self.shape_tiles.append(tile)
        self._grid(layout, self.shape_tiles, 4)
        layout.addStretch(1)
        return page

    def shape_image(self, shape):
        return render_cover(dict(self.state, text="", shape=shape), 112)

    def set_value(self, key, value):
        if self.state.get(key) == value:
            return
        self.state[key] = value
        if key == "zoom" and self.state["photo"] is not None:
            self.state["pan"] = clamp_pan(self.state["photo"], value, self.state["pan"])
        self.refresh()

    def pan_by(self, delta):
        photo = self.state["photo"]
        if photo is not None:
            self.state["pan"] = clamp_pan(photo, self.state["zoom"], self.state["pan"] + delta)
            self.refresh()

    def pick_photo(self):
        path, _ = QFileDialog.getOpenFileName(self, "Choose a photo", str(Path.home() / "Pictures"),
                                              "Images (*.jpg *.jpeg *.png *.webp *.bmp)")
        if not path:
            return
        reader = QImageReader(path)
        reader.setAutoTransform(True)
        image = reader.read()
        if image.isNull():
            InfoBar.error("", "That file couldn't be opened as an image.", duration=5000,
                          position=InfoBarPosition.TOP, parent=self)
            return
        side = min(image.width(), image.height())
        if side > 1600:
            image = image.scaled(round(image.width() * 1600 / side), round(image.height() * 1600 / side),
                                 Qt.AspectRatioMode.IgnoreAspectRatio, Qt.TransformationMode.SmoothTransformation)
        self.state.update(photo=image, zoom=100, pan=QPointF(0, 0))
        self.zoom.setValue(100)
        self.refresh()

    def refresh(self):
        state = self.state
        has_photo = state["photo"] is not None
        for widget in (self.remove_photo, self.zoom, self.darken):
            widget.setEnabled(has_photo)
        self.drag_hint.setVisible(has_photo)
        self.preview.set_draggable(has_photo)
        self.font_box.blockSignals(True)
        self.font_box.setCurrentIndex(state["font"])
        self.font_box.blockSignals(False)
        if self.size_slider.value() != state["size"]:
            self.size_slider.setValue(state["size"])
        self.valign.setCurrentItem(state["valign"])
        self.align.setCurrentItem(state["align"])
        for swatch, selected in self.swatches:
            swatch.set_selected(selected())
        for tile in self.shape_tiles:
            tile.update()
        ratio = self.devicePixelRatioF()
        image = render_cover(state, round(self.preview.width() * ratio))
        image.setDevicePixelRatio(ratio)
        self.preview.set_image(image)

    def image(self):
        return render_cover(self.state)


class MainWindow(FluentWidget):
    notice = Signal(str)

    def __init__(self, store, api, jobs):
        super().__init__()
        self.setMicaEffectEnabled(False)
        self.setCustomBackgroundColor(QColor(243, 243, 243), QColor(32, 32, 32))
        self.setBackgroundColor(self._normalBackgroundColor())
        self._apply_window_frame()
        qconfig.themeChangedFinished.connect(self._apply_window_frame)
        self.store, self.api, self.jobs = store, api, jobs
        self.editor = Editor(api)
        self.art = Art(store, api, jobs)
        self.user_id = store.get("user_id", "")
        self.source = None
        self.library = None
        self.source_key = None
        self.pane_key = None
        self.refresh_id = None
        self.playlists_ready = False
        self.sort_order = None
        self.undo_stack = []
        self.pending_writes = 0
        self.liked = {}
        self.labels = {}
        self.members = {}
        self.index_pending = set()
        self.focus_origin = "center"
        self.cover_images = None
        self.details_images = None
        self.details_icon = None
        self.overview = (None, [])
        self.offline = False
        self.offline_bar = None
        self.refreshed = 0.0
        self.notice_bar = None
        self.last_notice = ""
        self.playback = None
        self.playback_clock = 0.0
        self.player_song = None
        self.player_images = None
        self.player_polling = False
        self.polled = 0.0
        self.pending_volume = None
        self.unmute_volume = 50
        self.player_epoch = 0
        self.jobs.on_error = self.show_error
        self.api.on_wait = lambda seconds: self.notice.emit(f"Spotify is busy. Retrying in {round(seconds)} seconds.")
        self.notice.connect(self.show_notice)
        self.setWindowTitle(APP_NAME)
        self.setWindowIcon(QIcon(str(ICON)))
        screen = QGuiApplication.primaryScreen().availableGeometry()
        self.resize(min(1500, screen.width() - 40), min(900, screen.height() - 40))
        self.setMinimumHeight(600)

        self.sidebar_model = SidebarModel()
        self.sidebar_model.user_id = self.user_id
        self.song_model = SongModel(self.art)
        self.proxy = SongProxy()
        self.proxy.setSourceModel(self.song_model)
        self.pane_model = SourceModel()
        self.pane_proxy = SongProxy()
        self.pane_proxy.setSourceModel(self.pane_model)

        self.connect_page = ConnectPage()
        self.sidebar = Sidebar(self.sidebar_model, self.art)
        self.page = PlaylistPage(self.proxy)
        self.pane = SourcePane(self.pane_model, self.pane_proxy, self.art, api, jobs)
        self.details = DetailsPane()
        self.right = RightPanel(self.pane, self.details)
        self.player = PlayerBar()
        self.feed = Feed(jobs, self.song_model, self.page.table.center_row, self.loaded, self.load_failed)
        self.pane_feed = Feed(jobs, self.pane_model, self.pane.center_row, self.pane_loaded, self.pane_failed, 2)
        self.splitter = QSplitter(Qt.Orientation.Horizontal)
        for widget in (self.sidebar, Surface(self.page), Surface(self.right)):
            self.splitter.addWidget(widget)
        self.splitter.setStretchFactor(1, 1)
        self.splitter.splitterMoved.connect(self.panes_moved)
        self.splitter.setChildrenCollapsible(False)
        self.splitter.setHandleWidth(8)
        self.main = QWidget()
        main_layout = QVBoxLayout(self.main)
        main_layout.setContentsMargins(0, 0, 12, 0)
        main_layout.setSpacing(0)
        main_layout.addWidget(self.splitter, 1)
        main_layout.addWidget(self.player)
        self.stack = QStackedWidget()
        self.stack.addWidget(self.connect_page)
        self.stack.addWidget(self.main)
        layout = QVBoxLayout(self)
        layout.setContentsMargins(0, self.titleBar.height(), 0, 0)
        layout.addWidget(self.stack)
        self.titleBar.raise_()

        self.open_timer = QTimer(self)
        self.open_timer.setSingleShot(True)
        self.open_timer.setInterval(120)
        self.open_timer.timeout.connect(self.open_current)
        self.retry_timer = QTimer(self)
        self.retry_timer.setInterval(15000)
        self.retry_timer.timeout.connect(self.retry_connection)
        self.player_timer = QTimer(self)
        self.player_timer.setSingleShot(True)
        self.player_timer.timeout.connect(self.poll_player)
        self.tick_timer = QTimer(self)
        self.tick_timer.setInterval(500)
        self.tick_timer.timeout.connect(self.tick_player)
        self.volume_timer = QTimer(self)
        self.volume_timer.setSingleShot(True)
        self.volume_timer.setInterval(250)
        self.volume_timer.timeout.connect(self.send_volume)
        self._wire()
        self._shortcuts()
        self._restore_layout()
        self.theme_listener = SystemThemeListener(self)
        self.theme_listener.start()
        self.mcp = mcp_control.McpRuntime(self, sys.modules[__name__])

    def _wire(self):
        self.connect_page.connect_requested.connect(self.login)
        self.connect_page.cancel_requested.connect(self.api.cancel_login)
        self.connect_page.check_requested.connect(self.check_client)
        self.sidebar.filter.textChanged.connect(self.sidebar_model.set_query)
        self.sidebar_model.rebuilt.connect(self.select_source_row)
        self.sidebar_model.rebuilt.connect(self.refresh_picker)
        self.sidebar.view.selectionModel().currentChanged.connect(lambda *_: self.open_timer.start())
        self.sidebar.view.customContextMenuRequested.connect(self.sidebar_menu)
        self.sidebar.view.dropped.connect(lambda playlist, songs: self.add_songs(playlist, songs))
        self.sidebar.new.clicked.connect(self.new_menu)
        self.sidebar.folders.clicked.connect(self.open_spotify_app)
        self.sidebar.settings.clicked.connect(self.account_menu)
        page = self.page
        page.play.clicked.connect(self.play_all)
        page.clear.clicked.connect(page.table.clearSelection)
        page.edit.clicked.connect(lambda: self.edit_details(self.source))
        page.open.clicked.connect(self.open_in_spotify)
        page.message_button.clicked.connect(self.open_in_spotify)
        page.more.clicked.connect(self.header_menu)
        page.save_as.clicked.connect(lambda: self.save_library(self.library))
        page.range.currentIndexChanged.connect(self.change_range)
        page.duplicates.clicked.connect(self.find_duplicates)
        page.filter.textChanged.connect(self.proxy.set_query)
        page.sort.currentIndexChanged.connect(lambda _: self.preview_sort())
        page.direction.clicked.connect(lambda: (page.set_descending(not page.descending), self.preview_sort()))
        page.save_order.clicked.connect(self.save_order)
        page.move_to.build = lambda: self.target_menu(True)
        page.copy_to.build = lambda: self.target_menu(False)
        page.remove.clicked.connect(self.remove_selected)
        table = page.table
        table.customContextMenuRequested.connect(self.table_menu)
        table.reorder_requested.connect(self.drop_reorder)
        table.insert_requested.connect(lambda songs, row: self.add_songs(self.source, songs, row))
        table.doubleClicked.connect(lambda _: self.play_selected())
        table.verticalScrollBar().valueChanged.connect(lambda _: self.feed.focus())
        table.selectionModel().selectionChanged.connect(lambda *_: self.selection_changed("center"))
        pane = self.pane
        pane.picker.currentIndexChanged.connect(lambda _: self.picked())
        pane.add_requested.connect(self.add_to_open)
        pane.view.customContextMenuRequested.connect(self.pane_menu)
        pane.view.doubleClicked.connect(lambda index: self.play_from(
            "pane", self.pane_proxy.mapToSource(index).row()))
        pane.view.selectionModel().selectionChanged.connect(lambda *_: self.selection_changed("pane"))
        pane.view.verticalScrollBar().valueChanged.connect(lambda _: self.pane_feed.focus())
        pane.failed.connect(self.show_error)
        self.details.open_requested.connect(self.open_playlist_id)
        player = self.player
        player.play.clicked.connect(self.toggle_playback)
        player.previous.clicked.connect(lambda: self.player_do(lambda: self.api.skip(False)))
        player.next.clicked.connect(lambda: self.player_do(lambda: self.api.skip(True)))
        player.shuffle.clicked.connect(self.toggle_shuffle)
        player.repeat.clicked.connect(self.cycle_repeat)
        player.seek.committed.connect(self.seek_to)
        player.volume.committed.connect(self.change_volume)
        player.mute.clicked.connect(self.toggle_mute)
        player.like.clicked.connect(self.like_playing)
        player.add.clicked.connect(self.add_playing_menu)
        player.device.clicked.connect(self.device_menu)
        self.art.ready.connect(self.repaint_art)

    def _shortcuts(self):
        table = self.page.table
        for keys, slot, widget in (
                ("Ctrl+N", lambda: self.new_playlist(), self), ("F2", self.rename_current, self),
                ("Ctrl+Z", self.undo, self), ("Ctrl+F", self.focus_filter, self),
                ("Delete", self.delete_selected_playlists, self.sidebar.view),
                ("Ctrl+Shift+F", self.focus_search, self), ("Ctrl+I", self.toggle_details, self),
                ("Ctrl+Shift+M", lambda: self.mcp.open_settings(), self), ("F5", self.refresh_now, self),
                ("Delete", self.remove_selected, table), ("Alt+Up", lambda: self.move_selection(-1), table),
                ("Alt+Down", lambda: self.move_selection(1), table), ("Return", self.play_selected, table),
                ("Enter", self.play_selected, table)):
            shortcut = QShortcut(QKeySequence(keys), widget)
            shortcut.setContext(Qt.ShortcutContext.WindowShortcut if widget is self
                                else Qt.ShortcutContext.WidgetWithChildrenShortcut)
            shortcut.activated.connect(slot)

    def _restore_layout(self):
        geometry = self.store.get("geometry")
        if geometry:
            self.restoreGeometry(QByteArray.fromBase64(geometry.encode()))
        sizes = self.store.get("panes")
        self.default_panes = not (sizes and len(sizes) == 3)
        if not self.default_panes:
            self.splitter.setSizes(sizes)
        self.right.set_tab(self.store.get("right_tab", "add"))
        self.page.range.blockSignals(True)
        self.page.range.setCurrentIndex(next((i for i, (key, _) in enumerate(TOP_RANGES)
                                              if key == self.store.get("top_range", "short_term")), 0))
        self.page.range.blockSignals(False)
        self.pane.wanted = tuple(self.store.get("pane_source") or ("search", ""))

    def _apply_window_frame(self):
        if sys.platform != "win32":
            return
        hwnd = int(self.winId())
        dwm = ctypes.windll.dwmapi
        dark = ctypes.c_int(1 if isDarkTheme() else 0)
        dwm.DwmSetWindowAttribute(hwnd, 20, ctypes.byref(dark), ctypes.sizeof(dark))
        build = sys.getwindowsversion().build
        if build >= 22523:
            none = ctypes.c_int(1)
            dwm.DwmSetWindowAttribute(hwnd, 38, ctypes.byref(none), ctypes.sizeof(none))
        elif build >= 22000:
            off = ctypes.c_int(0)
            dwm.DwmSetWindowAttribute(hwnd, 1029, ctypes.byref(off), ctypes.sizeof(off))
        self.windowEffect.addShadowEffect(self.winId())

    def bring_to_front(self):
        self.show()
        self.setWindowState((self.windowState() & ~Qt.WindowState.WindowMinimized) | Qt.WindowState.WindowActive)
        self.raise_()
        self.activateWindow()

    def showEvent(self, event):
        super().showEvent(event)
        self._apply_window_frame()
        self.art.ratio = self.devicePixelRatioF()

    def changeEvent(self, event):
        super().changeEvent(event)
        if (event.type() != QEvent.Type.ActivationChange or not self.isActiveWindow()
                or not hasattr(self, "volume_timer")):
            return
        if self.stack.currentWidget() is self.connect_page:
            self.connect_page.paste_from_clipboard()
            return
        if self.offline:
            return
        if time.monotonic() - self.polled > 5:
            self.schedule_player(300)
        if self.playlists_ready and not self.pending_writes and time.monotonic() - self.refreshed > 60:
            self.refresh_library()

    def panes_moved(self, *_):
        self.default_panes = False

    def fit_panes(self):
        total = sum(self.splitter.sizes())
        if not self.default_panes or not total:
            return
        side = self.sidebar.minimumWidth() + (40 if total >= 1200 else 0)
        right = max(self.right.minimumWidth(), min(340, round(total * 0.24)))
        self.splitter.setSizes([side, total - side - right, right])

    def resizeEvent(self, event):
        super().resizeEvent(event)
        if getattr(self, "default_panes", False):
            QTimer.singleShot(0, self.fit_panes)

    def closeEvent(self, event):
        self.mcp.shutdown()
        self.api.cancel_login()
        self.store.set(geometry=bytes(self.saveGeometry().toBase64()).decode(),
                       panes=None if self.default_panes else self.splitter.sizes(), right_tab=self.right.tab)
        self.theme_listener.terminate()
        super().closeEvent(event)

    def start(self):
        if self.api.connected():
            self.show_main()
        else:
            self.show_connect()

    def show_connect(self, message=None):
        self.connect_page.set_busy(False)
        self.connect_page.client_id.setText(self.store.get("client_id", ""))
        self.stack.setCurrentWidget(self.connect_page)
        self.stop_player()
        self.connect_page.paste_from_clipboard()
        if message:
            InfoBar.warning("", message, duration=6000, position=InfoBarPosition.TOP, parent=self)

    def show_main(self):
        self.stack.setCurrentWidget(self.main)
        self.sidebar.account.set_text(self.store.get("display_name") or "")
        self.schedule_player(300)
        cached = self.store.cache("playlists")
        if cached.get("v") == CACHE_VERSION and self.user_id and cached.get("user_id") == self.user_id:
            self.sidebar_model.liked_total = cached.get("liked_total")
            self.sidebar_model.reset(cached.get("playlists") or [])
            self.restore_source()
        self.load_index()
        self.refresh_picker()
        self.refresh_library()

    def login(self, client_id):
        self.connect_page.set_busy(True)
        self.jobs.submit(lambda: self.api.login(client_id), self.on_login, self.on_login_failed, priority=0)

    def on_login(self, _):
        self.connect_page.set_busy(False)
        self.show_main()

    def on_login_failed(self, error):
        self.connect_page.set_busy(False)
        if getattr(error, "reason", "") != "CANCELLED":
            self.show_error(error, auth_page=False)

    def sign_out(self):
        self.api.sign_out()
        self.store.clear_cache()
        self.feed.stop()
        self.pane_feed.stop()
        self.undo_stack.clear()
        self.close_notice()
        self.stop_player()
        self.sidebar.account.set_text("")
        self.source = self.library = self.source_key = self.pane_key = None
        self.playlists_ready = False
        self.sidebar_model.reset([])
        self.song_model.set_songs([])
        self.pane_model.clear()
        for data in (self.members, self.labels, self.liked):
            data.clear()
        self.index_pending.clear()
        self.store.set(user_id="", display_name="", last_source=None)
        self.user_id = ""
        self.right.show_empty()
        self.show_connect()

    def change_client_id(self):
        self.sign_out()
        self.connect_page.client_id.clear()
        self.connect_page.client_id.setFocus()

    def account_menu(self):
        menu = RoundMenu(parent=self)
        if self.mcp.busy():
            menu.addAction(Action("Stop AI mouse (Esc)", triggered=self.mcp.stop_if_busy))
            menu.addSeparator()
        menu.addAction(Action("AI control (MCP)...", triggered=self.mcp.open_settings))
        menu.addSeparator()
        menu.addAction(Action("Refresh now", triggered=self.refresh_now))
        menu.addSeparator()
        menu.addAction(Action("Change Client ID", triggered=self.change_client_id))
        menu.addAction(Action("Sign out", triggered=self.sign_out))
        button = self.sidebar.settings
        menu.exec(button.mapToGlobal(button.rect().topLeft()), aniType=MenuAnimationType.PULL_UP)

    def refresh_library(self):
        token = self.refresh_id = object()
        self.refreshed = time.monotonic()
        self.jobs.submit(self.api.me, self.on_me, priority=0)
        self.jobs.submit(lambda: self.api.playlists(0), lambda page: self.on_playlists(token, page), priority=0)
        self.jobs.submit(lambda: self.api.page("/me/tracks", 0, 1), self.on_liked_total, lambda error: None,
                         priority=6)

    def refresh_now(self):
        if self.offline or not self.playlists_ready:
            return
        self.refresh_library()
        if self.pending_writes:
            return
        if self.library:
            self.open_source("library", self.library, force=True)
        if self.pane_key and self.pane_key[0] != "search":
            self.pick_source(force=True)

    def on_me(self, me):
        changed = me["id"] != self.user_id
        if changed:
            self.user_id = me["id"]
            self.sidebar_model.set_user(self.user_id)
        name = me.get("display_name") or me["id"]
        self.store.set(user_id=me["id"], display_name=name)
        self.sidebar.account.set_text(name)
        if changed and self.playlists_ready:
            self.save_playlists()
            self.sync_sources(reopen=True)

    def on_liked_total(self, page):
        self.sidebar_model.liked_total = page.get("total", 0)
        self.sidebar_model.rebuild()

    def on_playlists(self, token, page):
        if token is not self.refresh_id:
            return
        total = page.get("total", 0)
        fresh = [None] * total
        progressive = not self.sidebar_model.playlists
        state = {"pending": 0}

        def place(offset, items):
            playlists = [playlist_from_api(item) for item in items if item]
            fresh[offset:offset + len(playlists)] = playlists
            if progressive:
                self.sidebar_model.reset(fresh)

        def done(offset, result):
            if token is not self.refresh_id:
                return
            place(offset, result.get("items") or [])
            state["pending"] -= 1
            if not state["pending"]:
                self.playlists_loaded([p for p in fresh if p])

        place(0, page.get("items") or [])
        for offset in range(PAGE, total, PAGE):
            state["pending"] += 1
            self.jobs.submit(lambda o=offset: self.api.playlists(o), lambda result, o=offset: done(o, result),
                             priority=1)
        if not state["pending"]:
            self.playlists_loaded([p for p in fresh if p])

    def current_view(self, playlist, listing=False):
        pid = playlist["id"]
        if not self.editor.stale(pid, playlist["snapshot_id"]):
            return playlist
        fixed = dict(playlist, snapshot_id=self.editor.snapshots[pid])
        local = self.sidebar_model.find(pid)
        if listing and local:
            fixed["total"] = local["total"]
        return fixed

    def playlists_loaded(self, playlists):
        playlists = [self.current_view(playlist, True) for playlist in playlists]
        self.sidebar_model.reset(playlists)
        self.save_playlists()
        self.playlists_ready = True
        if self.user_id:
            self.sync_sources()

    def sync_sources(self, reopen=False):
        if not self.source_key:
            self.restore_source()
        elif self.source:
            fresh = self.sidebar_model.find(self.source["id"])
            if not fresh:
                self.open_first()
            elif reopen or (fresh["snapshot_id"] != self.source["snapshot_id"] and not self.pending_writes):
                self.open_source("playlist", fresh, force=True)
            else:
                self.source = fresh
                self.update_header()
        if self.pane_key and self.pane_key[0] == "playlist" and not self.pending_writes:
            fresh = self.sidebar_model.find(self.pane_key[1])
            if fresh and self.cached_songs(fresh) is None and not (self.source and self.source["id"] == fresh["id"]):
                self.pick_source(force=True)
        self.build_index()

    def save_playlists(self):
        data = {"v": CACHE_VERSION, "user_id": self.user_id, "liked_total": self.sidebar_model.liked_total,
                "playlists": [p for p in self.sidebar_model.playlists if p]}
        self.jobs.submit(lambda: self.store.save_cache("playlists", data), priority=8)

    def save_songs(self, pid, snapshot, songs):
        data = {"v": CACHE_VERSION, "snapshot_id": snapshot, "songs": songs}
        self.jobs.submit(lambda: self.store.save_cache(pid, data), priority=8)
        self.index_set(pid, snapshot, [song["uri"] for song in songs if song])

    def cached_songs(self, playlist):
        cached = self.store.cache(playlist["id"])
        songs = cached.get("songs") or []
        if (cached.get("v") == CACHE_VERSION and cached.get("snapshot_id") == playlist["snapshot_id"]
                and len(songs) == playlist["total"]):
            return songs
        return None

    def cached_liked(self):
        cached = self.store.cache("liked")
        return (cached.get("songs") or []) if cached.get("v") == CACHE_VERSION else []

    def start_liked(self, feed):
        songs = self.cached_liked()

        def reuse(total, first):
            same = (songs and len(songs) == total and first and songs[0]["uri"] == first[0]["uri"]
                    and songs[0]["added_at"] == first[0]["added_at"])
            if same:
                feed.show(songs)
            return same

        if songs:
            feed.model.set_songs(songs)
        feed.start(self.api.liked, len(songs) or self.sidebar_model.liked_total or 0, reuse, keep=bool(songs))

    def load_index(self):
        cached = self.store.cache("index")
        if cached.get("v") == CACHE_VERSION and not self.members:
            self.members = {pid: [snapshot, set(uris)] for pid, (snapshot, uris) in
                            (cached.get("members") or {}).items()}

    def build_index(self):
        playlists = [p for p in self.sidebar_model.playlists if self.sidebar_model.editable(p)]
        live = {p["id"] for p in playlists}
        for pid in [pid for pid in self.members if pid not in live]:
            del self.members[pid]
        for playlist in playlists:
            known = self.members.get(playlist["id"])
            if known and known[0] == playlist["snapshot_id"]:
                continue
            songs = self.cached_songs(playlist)
            if songs is not None:
                self.members[playlist["id"]] = [playlist["snapshot_id"], {song["uri"] for song in songs if song}]
            else:
                self.index_fetch(playlist)
        if not self.index_pending:
            self.save_index()

    def index_fetch(self, playlist):
        pid, snapshot = playlist["id"], playlist["snapshot_id"]
        known = self.members.get(pid)
        if pid in self.index_pending or (known and known[0] == snapshot):
            return
        self.index_pending.add(pid)

        def finish():
            self.index_pending.discard(pid)
            if not self.index_pending:
                self.save_index()
                self.update_details()

        def done(uris):
            self.members[pid] = [snapshot, set(uris)]
            finish()

        self.jobs.submit(lambda: self.api.all_uris(pid), done, lambda error: finish(), priority=7)

    def index_set(self, pid, snapshot, uris):
        self.members[pid] = [snapshot, set(uris)]
        if not self.index_pending:
            self.save_index()

    def save_index(self):
        data = {"v": CACHE_VERSION, "members": {pid: [snapshot, sorted(uris)]
                                                for pid, (snapshot, uris) in self.members.items()}}
        self.jobs.submit(lambda: self.store.save_cache("index", data), priority=8)

    def restore_source(self):
        last = self.store.get("last_source")
        if last and last[0] == "playlist" and self.sidebar_model.find(last[1]):
            self.open_source("playlist", self.sidebar_model.find(last[1]))
        elif last and last[0] == "library" and last[1] in LIBRARY_NAMES:
            self.open_source("library", last[1])
        else:
            self.open_first()

    def open_first(self):
        mine = [p for p in self.sidebar_model.playlists if self.sidebar_model.editable(p)]
        if mine:
            self.open_source("playlist", mine[0])
        else:
            self.open_source("library", LIKED)

    def selected_playlists(self):
        view = self.sidebar.view
        return [index.data(ROLE.UserRole) for index in sorted(view.selectedIndexes(), key=lambda i: i.row())
                if index.data(KIND_ROLE) == "playlist"]

    def open_current(self):
        if len(self.sidebar.view.selectedIndexes()) > 1:
            return
        index = self.sidebar.view.currentIndex()
        if index.isValid() and index.data(KIND_ROLE) in ("playlist", "library"):
            self.open_source(index.data(KIND_ROLE), index.data(ROLE.UserRole))

    def open_playlist_id(self, pid):
        playlist = self.sidebar_model.find(pid)
        if playlist:
            self.open_source("playlist", playlist)

    def select_source_row(self):
        row = self.sidebar_model.row_of(self.source_key) if self.source_key else -1
        view = self.sidebar.view
        view.selectionModel().blockSignals(True)
        if row >= 0:
            view.setCurrentIndex(self.sidebar_model.index(row))
        else:
            view.clearSelection()
        view.selectionModel().blockSignals(False)
        view.updateSelectedRows()

    def editable_source(self):
        return bool(self.source) and self.sidebar_model.editable(self.source)

    def owned_source(self):
        return bool(self.source) and self.sidebar_model.owned(self.source)

    def open_source(self, kind, value, force=False):
        key = (kind, value["id"] if kind == "playlist" else value)
        if key == self.source_key and not force:
            return
        self.feed.stop()
        self.source_key = key
        self.source = value if kind == "playlist" else None
        self.library = value if kind == "library" else None
        self.reset_tools()
        self.select_source_row()
        self.store.set(last_source=list(key))
        self.pane_model.set_in_playlist(())
        self.song_model.added_header = "Played" if self.library == RECENT else "Date added"
        self.page.table.editable = self.editable_source()
        self.update_header()
        self.update_pane_add()
        self.page.show_table()
        if self.library == LIKED:
            self.start_liked(self.feed)
        elif self.library == TOP:
            time_range = TOP_RANGES[self.page.range.currentIndex()][0]
            self.feed.start(lambda offset: self.api.top(time_range, offset))
        elif self.library == RECENT:
            self.feed.start(self.api.recent)
        elif not self.sidebar_model.editable(value):
            self.feed.stop()
            self.song_model.set_songs([])
            self.page.show_message(MSG_VIEW_ONLY)
            self.selection_changed("center")
        else:
            songs = self.cached_songs(value)
            if songs is not None:
                self.feed.show(songs)
            else:
                pid = value["id"]
                self.feed.start(lambda offset: self.api.items(pid, offset), value["total"])

    def load_failed(self, error):
        if self.source and getattr(error, "status", 0) == 403:
            self.song_model.set_songs([])
            self.page.show_message(MSG_VIEW_ONLY)
            return
        self.show_error(error)

    def loaded(self):
        songs = list(self.song_model.songs)
        if self.source:
            pid, snapshot = self.source["id"], self.source["snapshot_id"]
            if not self.pending_writes:
                self.editor.known(pid, snapshot)
            self.save_songs(pid, snapshot, songs)
            self.pane_model.set_in_playlist(song["uri"] for song in songs)
            if not songs:
                self.page.show_message("This playlist is empty. Turn on Add songs to search Spotify or pull songs "
                                       "from your other playlists.", button=False)
        elif self.library == LIKED:
            data = {"v": CACHE_VERSION, "songs": songs}
            self.jobs.submit(lambda: self.store.save_cache("liked", data), priority=8)
            self.liked.update((song["uri"], True) for song in songs)
            self.sidebar_model.liked_total = len(songs)
        self.update_header()
        self.selection_changed("center")

    def update_header(self):
        page = self.page
        editable, owned = self.editable_source(), self.owned_source()
        count, complete = self.song_model.rowCount(), self.feed.complete
        length = sum(song["duration_ms"] for song in self.song_model.songs if song) if complete else 0
        if self.source:
            p = self.source
            meta = ["Collaborative" if p["collaborative"] else "Public" if p["public"] else "Private"]
            if not owned:
                meta.append(f"by {p['owner_name']}")
            if editable:
                meta.append(plural(count if complete else p["total"], "song"))
            if length:
                meta.append(format_total(length))
            page.set_header(p["name"], ", ".join(meta))
            self.set_cover(p["images"])
        elif self.library:
            meta = {LIKED: [], TOP: [f"Most played, {self.page.range.currentText().lower()}"],
                    RECENT: ["Your last 50 plays"]}[self.library]
            if complete:
                meta.append(plural(count, "song"))
            if length:
                meta.append(format_total(length))
            page.set_header(LIBRARY_NAMES[self.library], ", ".join(meta))
            self.set_cover([], LIBRARY_ICONS[self.library])
        else:
            page.set_header("", "")
            self.set_cover([])
        tools = editable or bool(self.library)
        opened = bool(self.source) or bool(self.library)
        page.play.setVisible(opened)
        page.wanted.update({page.edit: owned, page.duplicates: editable, page.save_as: bool(self.library)})
        page.range.setVisible(self.library == TOP)
        page.more.setVisible(opened)
        page.open.setVisible(bool(self.source) or self.library == LIKED)
        page.sort.setVisible(tools)
        page.filter.setVisible(tools)
        page.remove.setText("Unlike" if self.library == LIKED else "Remove")
        page.fit_commands()
        self.update_selection_bar()

    def set_cover(self, images, icon=None):
        pixmap = self.art.pixmap(images, HEADER_COVER, 0) if images else None
        self.page.set_cover(pixmap, icon)
        self.cover_images = images if images and not pixmap else None

    def repaint_art(self):
        for view in (self.sidebar.view, self.page.table, self.pane.view):
            view.viewport().update()
        if self.cover_images and self.source and self.source["images"] == self.cover_images:
            self.set_cover(self.cover_images)
        if self.details_images:
            pixmap = self.art.pixmap(self.details_images, DETAIL_ART, 0)
            if pixmap:
                self.right.set_cover(pixmap)
                self.details_images = None
        if self.player_images:
            pixmap = self.art.pixmap(self.player_images, PLAYER_ART, 0)
            if pixmap:
                self.player.set_cover(pixmap)
                self.player_images = None

    def open_in_spotify(self):
        if self.source:
            QDesktopServices.openUrl(QUrl(f"{OPEN_URL}/playlist/{self.source['id']}"))
        elif self.library == LIKED:
            QDesktopServices.openUrl(QUrl(f"{OPEN_URL}/collection/tracks"))

    def change_range(self, index):
        self.store.set(top_range=TOP_RANGES[index][0])
        if self.library == TOP:
            self.open_source("library", TOP, force=True)

    def toggle_details(self):
        self.right.set_tab("add" if self.right.tab == "details" else "details")

    def focus_search(self):
        self.right.set_tab("add")
        self.pane.select_key(("search", ""))
        self.pane.focus()

    def show_in_pane(self, key):
        self.right.set_tab("add")
        self.pane.select_key(key)

    def focus_filter(self):
        self.page.filter.setFocus()
        self.page.filter.selectAll()

    def refresh_picker(self):
        entries = [("Search Spotify", ("search", "")), ("Liked Songs", ("library", LIKED))]
        entries += [(f"Top tracks, {label.lower()}", ("top", key)) for key, label in TOP_RANGES]
        entries.append(("Recently played", ("library", RECENT)))
        entries += [(p["name"], ("playlist", p["id"])) for p in self.sidebar_model.editable_playlists()]
        if self.pane.set_entries(entries) or self.pane_key is None:
            self.pick_source()

    def picked(self):
        self.pane.wanted = self.pane.current_key()
        self.store.set(pane_source=list(self.pane.wanted))
        self.pick_source()

    def pick_source(self, force=False):
        key = self.pane.current_key()
        if key == self.pane_key and not force:
            return
        self.pane_key = key
        self.pane_feed.stop()
        kind, value = key
        self.pane.set_mode(kind == "search")
        self.update_pane_add()
        if kind == "playlist":
            playlist = self.sidebar_model.find(value)
            if not playlist:
                return
            if self.source and self.source["id"] == value and self.feed.complete:
                self.pane_feed.show(list(self.song_model.songs))
                return
            songs = self.cached_songs(playlist)
            if songs is not None:
                self.pane_feed.show(songs)
            else:
                self.pane_feed.start(lambda offset: self.api.items(value, offset), playlist["total"])
        elif kind == "top":
            self.pane_feed.start(lambda offset: self.api.top(value, offset))
        elif value == LIKED:
            self.start_liked(self.pane_feed)
        elif value == RECENT:
            self.pane_feed.start(self.api.recent)

    def pane_loaded(self):
        songs = list(self.pane_model.songs)
        kind, value = self.pane_key or ("", "")
        if kind == "playlist":
            playlist = self.sidebar_model.find(value)
            if playlist and not (self.source and self.source["id"] == value):
                if not self.pending_writes:
                    self.editor.known(value, playlist["snapshot_id"])
                self.save_songs(value, playlist["snapshot_id"], songs)
            if not songs:
                self.pane.show_hint("This playlist is empty.")
        elif value == LIKED:
            data = {"v": CACHE_VERSION, "songs": songs}
            self.jobs.submit(lambda: self.store.save_cache("liked", data), priority=8)
            self.liked.update((song["uri"], True) for song in songs)
        self.update_pane_add()

    def pane_failed(self, error):
        if getattr(error, "status", 0) == 403:
            self.pane_model.clear()
            self.pane.show_hint(MSG_VIEW_ONLY)
            return
        self.show_error(error)

    def update_pane_add(self):
        target = self.source["name"] if self.editable_source() else ""
        short = target if len(target) <= 26 else target[:25].rstrip() + "…"
        self.pane.delegate.can_add = bool(target)
        self.pane.view.viewport().update()
        count = len(self.pane.selected_songs())
        button = self.pane.add_button
        if not target:
            button.setText("Open one of your playlists to add songs")
        elif count:
            button.setText(f"Add {plural(count, 'song')} to {short}")
        else:
            button.setText(f"Select songs to add to {short}")
        button.setEnabled(bool(target) and bool(count))

    def selection_changed(self, origin):
        self.focus_origin = origin
        (self.page.table if origin == "center" else self.pane.view).updateSelectedRows()
        if origin == "center":
            self.update_selection_bar()
        else:
            self.update_pane_add()
        self.update_details()

    def update_selection_bar(self):
        page = self.page
        rows = page.table.selected_rows()
        songs = [self.song_model.songs[row] for row in rows if self.song_model.songs[row]]
        total = self.song_model.rowCount()
        editable = self.editable_source()
        if songs:
            length = format_total(sum(song["duration_ms"] for song in songs))
            text = f"{len(songs)} of {plural(total, 'song')} selected, {length}"
        elif self.feed.complete and total:
            length = format_total(sum(song["duration_ms"] for song in self.song_model.songs if song))
            text = f"{plural(total, 'song')}, {length}"
        else:
            text = ""
        page.selection.set_text(text)
        page.copy_to.setVisible(bool(songs) and (editable or bool(self.library)))
        page.move_to.setVisible(bool(songs) and editable)
        page.remove.setVisible(bool(songs) and (editable or self.library == LIKED))
        page.clear.setVisible(bool(songs))

    def focused(self):
        if self.focus_origin == "pane":
            rows = self.pane.selected_rows()
            return "pane", rows, [self.pane_model.songs[row] for row in rows if self.pane_model.songs[row]]
        rows = self.page.table.selected_rows()
        return "center", rows, [self.song_model.songs[row] for row in rows if self.song_model.songs[row]]

    def update_details(self):
        origin, rows, songs = self.focused()
        self.details_images = None
        if not songs:
            self.show_overview()
            return
        context = self.pane_key if origin == "pane" else self.source_key
        added = "Played" if context == ("library", RECENT) else "Added"
        if len(songs) > 1:
            artists = len({primary_artist(song) for song in songs})
            links = "\n".join(filter(None, (song_link(song) for song in songs)))
            self.right.present(f"{len(songs)} songs selected", plural(artists, "artist"), "",
                               self.summary_facts(songs, added), cover=False, link=links, copy_label="Copy links")
            return
        song = songs[0]
        kind, value = context or ("", "")
        playlist = self.sidebar_model.find(value) if kind == "playlist" else None
        facts = [("Length", format_length(song["duration_ms"]))]
        if song.get("release_date"):
            facts.append(("Released", format_release(song["release_date"])))
        if song.get("track_number"):
            track = str(song["track_number"])
            if song.get("total_tracks"):
                track += f" of {song['total_tracks']}"
            if (song.get("disc_number") or 1) > 1:
                track += f", disc {song['disc_number']}"
            facts.append(("Track", track))
        if song.get("album_type"):
            facts.append(("Album type", song["album_type"].capitalize()))
        if "explicit" in song:
            facts.append(("Explicit", "Yes" if song["explicit"] else "No"))
        label = self.label_for(song.get("album_id"))
        if label:
            facts.append(("Label", label))
        if song.get("isrc"):
            facts.append(("ISRC", song["isrc"]))
        if song.get("added_at") and (playlist or context in (("library", LIKED), ("library", RECENT))):
            facts.append((added, format_when(song["added_at"])))
        if playlist and playlist["collaborative"] and song.get("added_by"):
            facts.append(("Added by", "You" if song["added_by"] == self.user_id else song["added_by"]))
        if playlist:
            uris = (self.song_model if origin == "center" else self.pane_model).uris()
            copies = [i + 1 for i, uri in enumerate(uris) if uri == song["uri"]]
            if len(copies) > 1:
                more = " and more" if len(copies) > 8 else ""
                facts.append(("Copies", f"{len(copies)}, at {', '.join(map(str, copies[:8]))}{more}"))
        places = self.places_for(song["uri"], value if playlist else None)
        title = "Also in your playlists" if playlist else "In your playlists"
        note = "Still checking your playlists." if self.index_pending else ("" if places else "None")
        self.right.present(song["name"], ", ".join(song["artists"]), song["album"], facts,
                           self.details_pixmap(song["images"]), places_title=title, places=places, note=note,
                           link=song_link(song))

    def details_pixmap(self, images):
        pixmap = self.art.pixmap(images, DETAIL_ART, 0) if images else None
        self.details_images = images if images and not pixmap else None
        return pixmap

    def show_overview(self):
        complete = self.feed.complete
        songs = [song for song in self.song_model.songs if song] if complete else []
        if self.source:
            p = self.source
            facts = [("Owner", "You" if self.owned_source() else p["owner_name"]),
                     ("Privacy", "Collaborative" if p["collaborative"] else "Public" if p["public"] else "Private")]
            if self.editable_source():
                facts.append(("Songs", str(len(songs) if complete else p["total"])))
            title, subtitle, link = p["name"], p["description"], f"{OPEN_URL}/playlist/{p['id']}"
            images, icon = p["images"], None
        elif self.library:
            facts = [("Songs", str(len(songs)))] if complete else []
            title, subtitle, images, icon = LIBRARY_NAMES[self.library], "", [], LIBRARY_ICONS[self.library]
            link = f"{OPEN_URL}/collection/tracks" if self.library == LIKED else ""
        else:
            self.right.show_empty("Open a playlist to see its details.")
            return
        key = (self.source_key, complete, len(songs), self.source["snapshot_id"] if self.source else "")
        if self.overview[0] != key:
            added = "Played" if self.library == RECENT else "Added"
            self.overview = (key, self.summary_facts(songs, added, self.editable_source()))
        caption = "" if complete else "Loading the songs..."
        self.right.present(title, subtitle, caption, facts + self.overview[1], self.details_pixmap(images), link=link,
                           icon=icon)

    def summary_facts(self, songs, added="Added", duplicates=False):
        if not songs:
            return []
        facts = [("Length", format_total(sum(song["duration_ms"] for song in songs)))]
        dates = sorted(song["added_at"] for song in songs if song.get("added_at"))
        if dates:
            first, last = format_when(dates[0], False), format_when(dates[-1], False)
            facts.append((added, first if first == last else f"{first} to {last}"))
        counts = Counter(song["artists"][0] for song in songs if song["artists"])
        if counts and counts.most_common(1)[0][1] > 1:
            facts.append(("Top artists", ", ".join(f"{name} ({count})" for name, count in counts.most_common(3))))
        explicit = sum(1 for song in songs if song.get("explicit"))
        if explicit:
            facts.append(("Explicit", f"{explicit} of {len(songs)}"))
        if duplicates:
            extra = sum(len(group) - 1 for group in duplicate_groups(songs))
            facts.append(("Duplicates", f"{extra} extra {'copy' if extra == 1 else 'copies'}" if extra else "None"))
        return facts

    def label_for(self, album_id):
        if not album_id:
            return ""
        if album_id in self.labels:
            return "Loading..." if self.labels[album_id] is None else self.labels[album_id]
        self.labels[album_id] = None

        def done(data):
            self.labels[album_id] = album_label(data)
            self.update_details()

        self.jobs.submit(lambda: self.api.album(album_id), done,
                         lambda error: self.labels.__setitem__(album_id, ""), priority=3)
        return "Loading..."

    def places_for(self, uri, exclude):
        found = []
        for pid, (_, uris) in self.members.items():
            playlist = self.sidebar_model.find(pid) if pid != exclude and uri in uris else None
            if playlist:
                found.append((playlist["id"], playlist["name"]))
        return sorted(found, key=lambda entry: entry[1].casefold())

    def reset_tools(self):
        self.page.filter.blockSignals(True)
        self.page.filter.clear()
        self.page.filter.blockSignals(False)
        self.proxy.set_query("")
        self.cancel_preview()

    def cancel_preview(self):
        self.sort_order = None
        self.proxy.set_rank(None)
        self.page.sort.blockSignals(True)
        self.page.sort.setCurrentIndex(0)
        self.page.sort.blockSignals(False)
        self.page.direction.hide()
        self.page.save_order.hide()
        self.page.fit_commands()
        self.page.table.reorderable = self.editable_source()

    def preview_sort(self):
        index = self.page.sort.currentIndex()
        if index == 0:
            self.cancel_preview()
            return
        if not self.feed.complete:
            InfoBar.info("", MSG_WAIT, duration=3000, position=InfoBarPosition.TOP, parent=self)
            self.cancel_preview()
            return
        songs = self.song_model.songs
        key = SORT_KEYS[SORT_FIELDS[index - 1]]
        order = sorted(range(len(songs)), key=lambda i: key(songs[i]), reverse=self.page.descending)
        rank = [0] * len(order)
        for position, row in enumerate(order):
            rank[row] = position
        self.sort_order = order
        self.proxy.set_rank(rank)
        self.page.direction.show()
        self.page.save_order.setVisible(self.editable_source())
        self.page.fit_commands()
        self.page.table.reorderable = False

    def can_edit(self):
        if self.offline:
            InfoBar.warning("", MSG_OFFLINE_BANNER, duration=4000, position=InfoBarPosition.TOP, parent=self)
            return False
        return True

    def wait_notice(self):
        InfoBar.info("", MSG_WAIT, duration=3000, position=InfoBarPosition.TOP, parent=self)

    def ready_to_edit(self):
        if not self.editable_source() or not self.can_edit():
            return False
        if not self.feed.complete:
            self.wait_notice()
            return False
        return True

    def busy(self, title):
        tip = StateToolTip(title, "This can take a moment.", self)
        tip.move(tip.getSuitablePos())
        tip.show()
        return tip

    def write(self, label, run, pids, done=None, busy=None, note="", keep_pane=None):
        self.pending_writes += 1
        tip = self.busy(busy) if busy else None

        def finish():
            self.pending_writes -= 1
            if tip:
                tip.setContent("Done.")
                tip.setState(True)

        def ok(value):
            finish()
            result, undo = value if isinstance(value, tuple) else (None, value)
            if callable(undo):
                self.undo_stack.append((label, undo, pids))
                del self.undo_stack[:-UNDO_DEPTH]
            for pid in pids:
                self.after_write(pid, pid == keep_pane)
            self.notify(label + (note if callable(undo) else ""), callable(undo))
            if done:
                done(result)

        def failed(error):
            finish()
            self.show_error(error)
            for pid in pids:
                self.reload_playlist(pid)
            if not pids:
                self.refresh_library()

        self.jobs.write(run, ok, failed)

    def after_write(self, pid, keep_pane=False):
        playlist = self.sidebar_model.find(pid)
        if not playlist:
            return
        snapshot = self.editor.snapshots.get(pid, playlist["snapshot_id"])
        in_pane = self.pane_key == ("playlist", pid)
        if self.source and self.source["id"] == pid:
            self.source = dict(self.source, snapshot_id=snapshot, total=self.song_model.rowCount())
            self.sidebar_model.update(self.source)
            self.update_header()
            if not self.pending_writes and self.feed.complete:
                self.save_songs(pid, snapshot, list(self.song_model.songs))
            self.save_playlists()
        elif in_pane and keep_pane:
            self.sidebar_model.update(dict(playlist, snapshot_id=snapshot, total=self.pane_model.rowCount()))
            if not self.pending_writes and self.pane_feed.complete:
                self.save_songs(pid, snapshot, list(self.pane_model.songs))
            self.save_playlists()
        else:
            self.refresh_playlist(pid)
        if in_pane and not keep_pane:
            self.pick_source(force=True)

    def refresh_playlist(self, pid, then=None):
        def got(data):
            playlist = self.current_view(playlist_from_api(data))
            self.sidebar_model.update(playlist)
            self.save_playlists()
            is_open = bool(self.source) and self.source["id"] == pid
            if not is_open:
                if not self.pending_writes:
                    self.editor.known(pid, playlist["snapshot_id"])
                self.index_fetch(playlist)
                if self.pane_key == ("playlist", pid) and not self.pending_writes:
                    self.pick_source(force=True)
            else:
                self.source = dict(self.source, **{key: playlist[key] for key in (
                    "name", "description", "public", "collaborative", "images")})
                self.update_header()
            if then:
                then(playlist)

        self.jobs.submit(lambda: self.api.playlist(pid), got, lambda error: None, priority=3)

    def reload_playlist(self, pid):
        def reopen(playlist):
            if self.source and self.source["id"] == pid:
                self.open_source("playlist", playlist, force=True)
        self.refresh_playlist(pid, reopen)

    def undo(self):
        if not self.undo_stack or not self.can_edit():
            return
        label, undo, pids = self.undo_stack.pop()
        self.notify("Undoing...", info=True)
        self.pending_writes += 1

        def ok(_):
            self.pending_writes -= 1
            self.notify(f"Undone: {label[0].lower()}{label[1:]}", bool(self.undo_stack))
            self.liked.clear()
            self.show_playback()
            self.refresh_library()
            for pid in pids:
                self.reload_playlist(pid)
            if self.library == LIKED:
                self.open_source("library", LIKED, force=True)

        def failed(error):
            self.pending_writes -= 1
            self.show_error(error)
            self.close_notice()
            for pid in pids:
                self.reload_playlist(pid)

        self.jobs.write(undo, ok, failed)

    def add_to_open(self, songs):
        if not self.editable_source():
            InfoBar.info("", "Open one of your playlists first, or drag the songs onto a playlist on the left.",
                         duration=4000, position=InfoBarPosition.TOP, parent=self)
            return
        self.add_songs(self.source, songs)

    def move_info(self, origin, rows):
        if origin == "center":
            if self.editable_source() and self.feed.complete:
                return self.source["id"], rows, self.song_model.uris(), origin
            return None
        if self.pane_key and self.pane_key[0] == "playlist" and self.pane_feed.complete:
            if not (self.source and self.source["id"] == self.pane_key[1]):
                return self.pane_key[1], rows, self.pane_model.uris(), origin
        return None

    def take_rows(self, move):
        _, rows, _, origin = move
        if origin == "center":
            self.cancel_preview()
            self.song_model.remove_rows(rows)
            self.pane_model.set_in_playlist(self.song_model.uris())
            self.update_header()
        else:
            self.pane_model.remove_rows(rows)
        self.selection_changed(origin)

    def add_songs(self, playlist, songs, position=None, move=None):
        songs = [song for song in songs if addable(song)]
        if not playlist or not songs or not self.can_edit():
            return
        pid = playlist["id"]
        is_open = bool(self.source) and self.source["id"] == pid
        if is_open and not self.feed.complete:
            self.wait_notice()
            return
        if move and move[0] == pid:
            return

        def proceed(existing):
            chosen = songs
            present = {song["uri"] for song in songs} & set(existing)
            if present:
                many = len(songs) > 1
                text = (f"{len(present)} of these songs {'is' if len(present) == 1 else 'are'} already in "
                        f"{playlist['name']}." if many else f"This song is already in {playlist['name']}.")
                answer = ask(self, "Already in the playlist", text,
                             ["Skip them", "Add anyway"] if many else ["Add anyway"])
                if answer is None:
                    return
                if many and answer == 0:
                    chosen = [song for song in songs if song["uri"] not in present]
            uris = [song["uri"] for song in chosen]
            if not uris and move is None:
                self.notify("Nothing to add. Those songs are already there.", info=True)
                return
            current = self.song_model.uris() if is_open else None
            if is_open and uris:
                at = len(current) if position is None else position
                stamp = now_stamp()
                self.cancel_preview()
                self.song_model.insert(at, [dict(song, added_at=stamp, added_by=self.user_id) for song in chosen])
                self.pane_model.set_in_playlist(self.song_model.uris())
                self.update_header()
            if move:
                self.take_rows(move)

            def run():
                undo_add = self.editor.add(pid, uris, current, position) if uris else None
                if not move:
                    return undo_add
                undo_remove = self.editor.remove_rows(move[0], move[1], move[2])
                return lambda: (undo_remove(), undo_add and undo_add())

            count = len(move[1]) if move else len(uris)
            self.write(f"{'Moved' if move else 'Added'} {plural(count, 'song')} to {playlist['name']}.", run,
                       [pid] + ([move[0]] if move else []), keep_pane=move[0] if move and move[3] == "pane" else None)

        known = self.members.get(pid)
        if is_open:
            proceed(self.song_model.uris())
        elif known and known[0] == playlist["snapshot_id"]:
            proceed(list(known[1]))
        else:
            self.jobs.submit(lambda: self.api.all_uris(pid), proceed, priority=0)

    def remove_selected(self):
        if self.library == LIKED:
            rows = self.page.table.selected_rows()
            self.set_liked([self.song_model.songs[row] for row in rows if self.song_model.songs[row]], False)
            return
        if not self.ready_to_edit():
            return
        current = self.song_model.uris()
        selected = self.page.table.selected_rows()
        rows = [row for row in selected if replace_safe([current[row]])]
        if len(rows) < len(selected):
            InfoBar.info("", "Local files and unavailable songs can't be changed through Spotify's API, so they "
                             "were left in place.", duration=5000, position=InfoBarPosition.TOP, parent=self)
        if rows:
            self.remove_rows(rows, f"Removed {plural(len(rows), 'song')}.")

    def remove_rows(self, rows, label):
        pid, current = self.source["id"], self.song_model.uris()
        self.cancel_preview()
        self.song_model.remove_rows(rows)
        self.pane_model.set_in_playlist(self.song_model.uris())
        self.update_header()
        self.selection_changed("center")
        self.write(label, lambda: self.editor.remove_rows(pid, rows, current), [pid],
                   note=f" Undo puts {'it' if len(rows) == 1 else 'them'} back with today's Date added.")

    def reorder(self, order, label, fast=False):
        if order == list(range(len(order))):
            return
        pid, current = self.source["id"], self.song_model.uris()
        self.song_model.reorder(order)
        self.write(label, lambda: self.editor.reorder(pid, current, order, fast), [pid],
                   busy="Saving the new order" if fast or len(order) > REPLACE_LIMIT else None)

    def move_selection(self, delta):
        if not self.ready_to_edit() or self.sort_order or self.proxy.query:
            return
        rows = self.page.table.selected_rows()
        count = self.song_model.rowCount()
        if not rows or (delta < 0 and rows[0] == 0) or (delta > 0 and rows[-1] == count - 1):
            return
        order = list(range(count))
        for row in (rows if delta < 0 else reversed(rows)):
            order[row + delta], order[row] = order[row], order[row + delta]
        self.reorder(order, f"Moved {plural(len(rows), 'song')} {'up' if delta < 0 else 'down'}.")

    def drop_reorder(self, rows, before):
        if not self.ready_to_edit():
            return
        moving = sorted(set(rows))
        chosen = set(moving)
        rest = [i for i in range(self.song_model.rowCount()) if i not in chosen]
        at = sum(1 for i in rest if i < before)
        self.reorder(rest[:at] + moving + rest[at:], f"Moved {plural(len(moving), 'song')}.")

    def save_order(self):
        if not self.ready_to_edit() or not self.sort_order:
            return
        order, current = self.sort_order, self.song_model.uris()

        def decide(count):
            if not count:
                self.cancel_preview()
                self.notify("The playlist is already in that order.", info=True)
                return
            fast = False
            if not replaceable(current) and count > MOVE_PROMPT:
                buttons = [f"Keep Date added ({count} requests, slower)"]
                if replace_safe(current):
                    buttons.append("Fast (songs after the first 100 get today's Date added)")
                answer = ask(self, "Save order", f"Saving this order takes {count} requests to Spotify.", buttons)
                if answer is None:
                    return
                fast = answer == 1
            self.cancel_preview()
            self.reorder(order, "Saved the new order.", fast)

        self.jobs.submit(lambda: len(plan_moves(order)), decide, priority=0)

    def find_duplicates(self):
        if not self.ready_to_edit():
            return
        songs = self.song_model.songs
        groups = duplicate_groups(songs)
        if not groups:
            InfoBar.success("", "No duplicates found.", duration=3000, position=InfoBarPosition.TOP, parent=self)
            return
        dialog = DuplicatesDialog(groups, songs, self)
        if dialog.exec():
            rows = dialog.rows()
            self.remove_rows(rows, f"Removed {plural(len(rows), 'duplicate')}.")

    def rename_current(self):
        index = self.sidebar.view.currentIndex()
        playlist = index.data(ROLE.UserRole) if self.sidebar.view.hasFocus() and index.isValid() else self.source
        if isinstance(playlist, dict):
            self.edit_details(playlist, full=False)

    def edit_details(self, playlist, full=True):
        if not playlist or not self.sidebar_model.owned(playlist) or not self.can_edit():
            return
        old = {key: playlist[key] for key in ("name", "description", "public", "collaborative")}
        dialog = DetailsDialog("Edit details" if full else "Rename", old, self, full=full)
        if not dialog.exec():
            return
        new = dialog.values()
        changed = {key: value for key, value in new.items() if value != old[key]}
        if not changed:
            return
        before = {key: old[key] for key in changed}
        updated = dict(playlist, **changed)
        self.sidebar_model.update(updated)
        if self.source and self.source["id"] == playlist["id"]:
            self.source = updated
            self.update_header()
        pid = playlist["id"]
        self.write(f"Saved changes to {updated['name']}.", lambda: self.editor.edit(pid, before, changed), [pid])

    def new_playlist(self, songs=None, move=None):
        if not self.can_edit():
            return
        dialog = DetailsDialog("New playlist", {}, self, yes="Create")
        if not dialog.exec():
            return
        values = dialog.values()
        uris = [song["uri"] for song in songs or [] if addable(song)]
        if move:
            self.take_rows(move)

        def run():
            made, undo = self.editor.create([(values["name"], uris, values["public"])])
            pid = made[0]["id"]
            extra = {key: values[key] for key in ("description", "collaborative") if values[key]}
            if extra:
                self.api.edit(pid, extra)
            if not move:
                return made, undo
            undo_remove = self.editor.remove_rows(move[0], move[1], move[2])
            return made, lambda: (undo_remove(), undo())

        self.write(f"Created {values['name']}.", run, [move[0]] if move else [],
                   done=lambda made: self.created(made, open_it=not songs),
                   keep_pane=move[0] if move and move[3] == "pane" else None)

    def created(self, made, open_it=True):
        for data in reversed(made):
            self.sidebar_model.insert(playlist_from_api(dict(data, owner=data.get("owner") or {"id": self.user_id})))
        self.save_playlists()
        if open_it and len(made) == 1:
            self.open_source("playlist", self.sidebar_model.find(made[0]["id"]))
        for data in made:
            self.refresh_playlist(data["id"])

    def delete_playlist(self, playlist):
        if playlist:
            self.delete_playlists([playlist])

    def delete_selected_playlists(self):
        self.delete_playlists(self.selected_playlists())

    def delete_playlists(self, playlists):
        if not playlists or not self.can_edit():
            return
        own = [p for p in playlists if self.sidebar_model.owned(p)]
        others = [p for p in playlists if not self.sidebar_model.owned(p)]
        if len(playlists) == 1:
            title = "Delete playlist?" if own else "Remove from your library?"
            label = f"{'Deleted' if own else 'Removed'} {playlists[0]['name']}."
        else:
            title = f"{'Delete' if own else 'Remove'} {plural(len(playlists), 'playlist')}?"
            label = f"{'Deleted' if own else 'Removed'} {plural(len(playlists), 'playlist')}."
        parts = []
        if own:
            parts.append(f"Spotify removes {quoted_names(own)} from your library. You can get "
                         f"{'it' if len(own) == 1 else 'them'} back for 90 days on spotify.com under Account, "
                         f"Recover playlists.")
        if others:
            parts.append(f"{quoted_names(others)} will be removed from your library.")
        box = MessageBox(title, "\n\n".join(parts), self)
        box.yesButton.setText("Delete" if own else "Remove")
        box.cancelButton.setText("Cancel")
        if not box.exec():
            return
        ids = [p["id"] for p in playlists]
        for pid in ids:
            self.sidebar_model.remove(pid)
            self.members.pop(pid, None)
        if self.source and self.source["id"] in ids:
            self.source_key = None
            self.open_first()

        def run():
            undos = [self.editor.delete(pid) for pid in ids]
            return lambda: [undo() for undo in reversed(undos)]

        self.write(label, run, [], done=lambda _: self.save_playlists())

    def set_privacy(self, playlists, public):
        playlists = [p for p in playlists if self.sidebar_model.owned(p) and p["public"] != public
                     and not (public and p["collaborative"])]
        if not playlists or not self.can_edit():
            return
        for playlist in playlists:
            self.sidebar_model.update(dict(playlist, public=public))
            if self.source and self.source["id"] == playlist["id"]:
                self.source = dict(self.source, public=public)
                self.update_header()

        def run():
            undos = [self.editor.edit(p["id"], {"public": p["public"]}, {"public": public}) for p in playlists]
            return lambda: [undo() for undo in reversed(undos)]

        self.write(f"Made {plural(len(playlists), 'playlist')} {'public' if public else 'private'}.", run,
                   [p["id"] for p in playlists])

    def add_to_many(self, songs, exclude=None):
        songs = [song for song in songs if addable(song)]
        if not songs or not self.can_edit():
            return
        dialog = TargetsDialog([p for p in self.sidebar_model.editable_playlists() if p["id"] != exclude],
                               len(songs), self)
        if not dialog.exec():
            return
        targets, skip = dialog.pick.chosen(), dialog.skip.isChecked()
        by_uri = {song["uri"]: song for song in songs}
        uris = list(by_uri) if skip else [song["uri"] for song in songs]
        open_id = self.source["id"] if self.editable_source() else None
        ids = [p["id"] for p in targets]
        if open_id in ids and not self.feed.complete:
            self.wait_notice()
            return
        current = None
        if open_id in ids:
            current = self.song_model.uris()
            batch = [uri for uri in uris if not (skip and uri in set(current))]
            if batch:
                stamp = now_stamp()
                self.cancel_preview()
                self.song_model.insert(len(current), [dict(by_uri[uri], added_at=stamp, added_by=self.user_id)
                                                      for uri in batch])
                self.pane_model.set_in_playlist(self.song_model.uris())
                self.update_header()

        def run():
            undos, changed, skipped = [], 0, 0
            for pid in ids:
                have = set(current) if pid == open_id else set(self.api.all_uris(pid)) if skip else set()
                batch = [uri for uri in uris if not (skip and uri in have)]
                skipped += len(uris) - len(batch)
                if batch:
                    undos.append(self.editor.add(pid, batch, current if pid == open_id else None))
                    changed += 1
            undo = (lambda: [step() for step in reversed(undos)]) if undos else None
            return (changed, skipped), undo

        def done(result):
            changed, skipped = result
            if not changed:
                self.notify("Nothing to add. Those songs are already in every playlist you picked.",
                                      bool(self.undo_stack))
                return
            text = f"Added {plural(len(uris), 'song')} to {plural(changed, 'playlist')}."
            if skipped:
                text += f" Skipped {skipped} that {'was' if skipped == 1 else 'were'} already there."
            self.notify(text, True)

        self.write(f"Added songs to {plural(len(ids), 'playlist')}.", run, ids, done=done,
                   busy="Adding songs" if len(ids) > 3 else None)

    def batch_menu(self, playlists, global_pos):
        editable = [p for p in playlists if self.sidebar_model.editable(p)]
        owned = [p for p in playlists if self.sidebar_model.owned(p)]
        to_private = [p for p in owned if p["public"]]
        to_public = [p for p in owned if not p["public"] and not p["collaborative"]]
        menu = RoundMenu(parent=self)
        header = Action(f"{plural(len(playlists), 'playlist')} selected")
        header.setEnabled(False)
        menu.addAction(header)
        menu.addSeparator()
        if len(editable) >= 2:
            menu.addAction(Action("Merge into a new playlist...", triggered=lambda: self.merge(editable)))
        if editable:
            menu.addAction(Action("Export CSV files...", triggered=lambda: self.export_many(editable)))
        if to_private:
            menu.addAction(Action(f"Make private ({len(to_private)})",
                                  triggered=lambda: self.set_privacy(to_private, False)))
        if to_public:
            menu.addAction(Action(f"Make public ({len(to_public)})",
                                  triggered=lambda: self.set_privacy(to_public, True)))
        menu.addSeparator()
        if owned and len(owned) < len(playlists):
            text = f"Delete or remove {plural(len(playlists), 'playlist')}"
        elif owned:
            text = f"Delete {plural(len(playlists), 'playlist')}"
        else:
            text = f"Remove {plural(len(playlists), 'playlist')} from library"
        menu.addAction(Action(text, triggered=lambda: self.delete_playlists(playlists)))
        menu.exec(global_pos)

    def change_cover(self, playlist):
        if not playlist or not self.sidebar_model.owned(playlist) or not self.can_edit():
            return
        editor = CoverEditor(playlist["name"], self)
        if not editor.exec():
            return
        try:
            data = cover_jpeg(editor.image())
        except ValueError as error:
            InfoBar.error("", str(error), duration=5000, position=InfoBarPosition.TOP, parent=self)
            return
        pid = playlist["id"]

        def run():
            self.api.upload_cover(pid, data)
            time.sleep(2)

        self.write(f"Changed the cover of {playlist['name']}.", run, [pid], busy="Uploading the cover")

    def playlist_songs(self, pid):
        if self.source and self.source["id"] == pid and self.feed.complete:
            songs = list(self.song_model.songs)
            return lambda: songs
        if self.pane_key == ("playlist", pid) and self.pane_feed.complete:
            songs = list(self.pane_model.songs)
            return lambda: songs
        return lambda: collect(lambda offset: self.api.items(pid, offset))

    def export_many(self, playlists):
        folder = QFileDialog.getExistingDirectory(self, "Choose a folder for the CSV files",
                                                  str(Path.home() / "Documents"))
        if not folder:
            return
        work = [(p["name"], self.playlist_songs(p["id"])) for p in playlists]

        def run():
            used = set()
            for name, fetch in work:
                base = safe_filename(name)
                path, number = Path(folder) / f"{base}.csv", 2
                while path.name.casefold() in used or path.exists():
                    path, number = Path(folder) / f"{base} ({number}).csv", number + 1
                used.add(path.name.casefold())
                write_csv(str(path), fetch())
            return len(work)

        self.jobs.submit(run, lambda count: self.notify(
            f"Exported {plural(count, 'playlist')} to {Path(folder).name}."), priority=0)

    def export_csv(self, playlist):
        safe = safe_filename(playlist["name"])
        path, _ = QFileDialog.getSaveFileName(self, "Export CSV", str(Path.home() / "Documents" / f"{safe}.csv"),
                                              "CSV files (*.csv)")
        if not path:
            return
        fetch = self.playlist_songs(playlist["id"])

        def run():
            songs = fetch()
            write_csv(path, songs)
            return len(songs)

        self.jobs.submit(run, lambda count: self.notify(
            f"Exported {plural(count, 'song')} to {Path(path).name}."), priority=0)

    def split(self, playlist):
        if not self.can_edit():
            return
        if playlist["total"] < 2:
            InfoBar.info("", "A playlist needs at least 2 songs to split.", duration=3000,
                         position=InfoBarPosition.TOP, parent=self)
            return
        dialog = SplitDialog(playlist, self)
        if not dialog.exec():
            return
        size, fetch = dialog.size.value(), self.playlist_songs(playlist["id"])

        def run():
            uris = [song["uri"] for song in fetch() if addable(song)]
            return self.editor.create([(f"{playlist['name']} ({number})", part, playlist["public"])
                                       for number, part in enumerate(chunks(uris, size), 1)])

        self.write(f"Split {playlist['name']}.", run, [], done=lambda made: self.created(made, open_it=False),
                   busy="Splitting the playlist")

    def merge(self, preset=None):
        if not self.can_edit():
            return
        dialog = MergeDialog(self.sidebar_model.editable_playlists(), self,
                             {p["id"] for p in preset or []})
        if not dialog.exec():
            return
        chosen, name, skip = dialog.chosen(), dialog.name.text().strip(), dialog.skip.isChecked()

        def run():
            uris = []
            for playlist in chosen:
                uris += [uri for uri in self.api.all_uris(playlist["id"]) if replace_safe([uri])]
            if skip:
                uris = list(dict.fromkeys(uris))
            return self.editor.create([(name, uris, False)])

        self.write(f"Created {name}.", run, [], done=self.created, busy="Merging playlists")

    def import_paste(self):
        if not self.can_edit():
            return
        dialog = PasteDialog(self)
        if dialog.exec():
            self.import_entries(dialog.name.text().strip(), dialog.entries())

    def import_csv(self):
        if not self.can_edit():
            return
        path, _ = QFileDialog.getOpenFileName(self, "Import CSV", str(Path.home() / "Documents"), "CSV files (*.csv)")
        if not path:
            return
        try:
            entries = read_csv(path)
        except (OSError, UnicodeDecodeError, csv.Error) as e:
            InfoBar.error("", f"That file couldn't be read: {e}", duration=6000, position=InfoBarPosition.TOP,
                          parent=self)
            return
        if not entries:
            InfoBar.warning("", "No songs were found in that file.", duration=4000, position=InfoBarPosition.TOP,
                            parent=self)
            return
        self.import_entries(Path(path).stem, entries)

    def match(self, artist, title):
        for query in search_queries(artist, title):
            items = self.api.search(query, 0, 5).get("tracks", {}).get("items") or []
            candidates = [song_from_item(item) for item in items if item]
            if candidates:
                return candidates
        return []

    def import_entries(self, name, entries):
        resolved = {i: entry for i, entry in enumerate(entries) if isinstance(entry, str)}
        lookups = [(i, entry) for i, entry in enumerate(entries) if isinstance(entry, tuple)]
        unsure = []
        state = {"left": len(lookups), "errors": 0}
        tip = self.busy("Finding songs") if lookups else None
        if tip:
            tip.setContent(f"0 of {len(lookups)}")

        def finish():
            if tip:
                tip.setContent("Done.")
                tip.setState(True)
            if state["errors"]:
                InfoBar.warning("", f"{plural(state['errors'], 'search')} failed. Those lines are listed for review.",
                                duration=5000, position=InfoBarPosition.TOP, parent=self)
            if unsure:
                dialog = ReviewDialog(sorted(unsure, key=lambda entry: entry[0]), self)
                if not dialog.exec():
                    return
                resolved.update(dialog.resolved())
            uris = [resolved[i] for i in sorted(resolved)]
            if not uris:
                InfoBar.warning("", "None of the songs were found, so no playlist was made.", duration=5000,
                                position=InfoBarPosition.TOP, parent=self)
                return
            self.write(f"Created {name} with {plural(len(uris), 'song')}.",
                       lambda: self.editor.create([(name, uris, False)]), [], done=self.created,
                       busy="Creating the playlist")

        def found(index, artist, title, candidates, error=False):
            match = next((song for song in candidates if is_sure(artist, title, song)), None)
            if match:
                resolved[index] = match["uri"]
            else:
                unsure.append((index, f"{artist} - {title}" if artist else title, candidates))
            state["left"] -= 1
            state["errors"] += error
            tip.setContent(f"{len(lookups) - state['left']} of {len(lookups)}")
            if not state["left"]:
                finish()

        for index, (artist, title) in lookups:
            self.jobs.submit(lambda a=artist, t=title: self.match(a, t),
                             lambda songs, i=index, a=artist, t=title: found(i, a, t, songs),
                             lambda error, i=index, a=artist, t=title: found(i, a, t, [], True), priority=3)
        if not lookups:
            finish()

    def save_library(self, key):
        if not key or not self.can_edit():
            return
        default = {LIKED: "My Liked Songs", TOP: f"My top tracks, {self.page.range.currentText().lower()}",
                   RECENT: "Recently played"}[key]
        dialog = LibraryDialog(key, default, self)
        if not dialog.exec():
            return
        name, limit = dialog.name.text().strip(), dialog.limit()
        songs = list(self.song_model.songs) if self.library == key and self.feed.complete else None
        time_range = TOP_RANGES[self.page.range.currentIndex()][0]

        def run():
            data = songs
            if data is None:
                data = (collect(self.api.liked) if key == LIKED else
                        collect(lambda offset: self.api.top(time_range, offset)) if key == TOP else
                        [song_from_item(item) for item in self.api.recent().get("items") or []])
            uris = list(dict.fromkeys(song["uri"] for song in data if addable(song)))
            return self.editor.create([(name, uris[:limit] if limit else uris, False)])

        self.write(f"Created {name}.", run, [], done=self.created, busy="Creating the playlist")

    def set_liked(self, songs, liked):
        uris = [song["uri"] for song in songs if addable(song)]
        if not uris or not self.can_edit():
            return
        for uri in uris:
            self.liked[uri] = liked
        label = (f"Added {plural(len(uris), 'song')} to Liked Songs." if liked else
                 f"Removed {plural(len(uris), 'song')} from Liked Songs.")

        def done(_):
            if self.library == LIKED:
                self.open_source("library", LIKED, force=True)
            if self.pane_key == ("library", LIKED):
                self.pick_source(force=True)

        self.write(label, lambda: self.editor.like(uris, liked), [], done=done)

    def check_liked(self, songs):
        uris = [song["uri"] for song in songs if addable(song) and song["uri"] not in self.liked][:LIBRARY_BATCH]
        if uris:
            self.jobs.submit(lambda: self.api.liked_status(uris),
                             lambda status: self.liked.update(zip(uris, status)), lambda error: None, priority=4)

    def play_selected(self):
        current = self.page.table.currentIndex()
        if current.isValid():
            self.play_from("center", self.proxy.mapToSource(current).row())

    def play_from(self, origin, row):
        songs = (self.song_model if origin == "center" else self.pane_model).songs
        if row < 0 or row >= len(songs) or not addable(songs[row]):
            return
        key = self.source_key if origin == "center" else self.pane_key
        if key and key[0] == "playlist":
            body = {"context_uri": f"spotify:playlist:{key[1]}", "offset": {"position": row}}
        else:
            body = {"uris": [song["uri"] for song in songs[row:row + 100] if addable(song)]}
        self.jobs.submit(lambda: self.api.play(body), lambda _: self.schedule_player(900), priority=0)

    def queue_songs(self, songs):
        uris = [song["uri"] for song in songs if addable(song)]
        if not uris:
            return

        def run():
            for uri in uris:
                self.api.queue(uri)

        self.jobs.submit(run, lambda _: self.notify(f"Added {plural(len(uris), 'song')} to the queue."), priority=0)

    def playlist_submenu(self, title, parent, pick, new, exclude=None, many=None):
        menu = RoundMenu(title, parent)
        menu.addAction(Action("New playlist...", triggered=new))
        if many:
            menu.addAction(Action("Several playlists...", triggered=many))
        menu.addSeparator()
        for playlist in self.sidebar_model.editable_playlists():
            if playlist["id"] != exclude:
                menu.addAction(Action(playlist["name"], triggered=lambda _=False, p=playlist: pick(p)))
        menu.setMaxVisibleItems(16)
        return menu

    def target_menu(self, move):
        rows = [row for row in self.page.table.selected_rows() if addable(self.song_model.songs[row])]
        songs = [self.song_model.songs[row] for row in rows]
        if not songs:
            return None
        info = self.move_info("center", rows) if move else None
        if move and not info:
            self.wait_notice()
            return None
        exclude = self.source["id"] if self.source else None
        many = None if move else (lambda: self.add_to_many(songs, exclude))
        return self.playlist_submenu("", self.page, lambda p: self.add_songs(p, songs, move=info),
                                     lambda: self.new_playlist(songs, info), exclude, many)

    def song_menu(self, origin, rows, global_pos):
        model = self.song_model if origin == "center" else self.pane_model
        rows = [row for row in rows if addable(model.songs[row])]
        songs = [model.songs[row] for row in rows]
        if not songs:
            return
        menu = RoundMenu(parent=self)
        menu.addAction(Action("Play", triggered=lambda: self.play_from(origin, rows[0])))
        menu.addAction(Action("Add to queue", triggered=lambda: self.queue_songs(songs)))
        menu.addSeparator()
        if origin == "pane" and self.editable_source():
            menu.addAction(Action(f"Add to {self.source['name']}", triggered=lambda: self.add_to_open(songs)))
        exclude = (self.source["id"] if self.source else None) if origin == "center" else (
            self.pane_key[1] if self.pane_key and self.pane_key[0] == "playlist" else None)
        menu.addMenu(self.playlist_submenu("Add to playlist", menu, lambda p: self.add_songs(p, songs),
                                           lambda: self.new_playlist(songs), exclude,
                                           lambda: self.add_to_many(songs, exclude)))
        move = self.move_info(origin, rows)
        if move:
            menu.addMenu(self.playlist_submenu("Move to playlist", menu,
                                               lambda p: self.add_songs(p, songs, move=move),
                                               lambda: self.new_playlist(songs, move), exclude))
        if origin == "center" and self.editable_source():
            menu.addAction(Action("Remove from playlist", triggered=self.remove_selected))
        menu.addSeparator()
        known = {self.liked.get(song["uri"]) for song in songs}
        if known != {True}:
            menu.addAction(Action("Like", triggered=lambda: self.set_liked(songs, True)))
        if known != {False}:
            menu.addAction(Action("Unlike", triggered=lambda: self.set_liked(songs, False)))
        self.check_liked(songs)
        menu.addSeparator()
        links = "\n".join(song_link(song) for song in songs)
        menu.addAction(Action("Copy song link" if len(songs) == 1 else "Copy song links",
                              triggered=lambda: QGuiApplication.clipboard().setText(links)))
        menu.addAction(Action("OPEN SPOTIFY", triggered=lambda: QDesktopServices.openUrl(QUrl(song_link(songs[0])))))
        menu.exec(global_pos)

    def table_menu(self, pos):
        rows = self.page.table.selected_rows()
        if rows:
            self.song_menu("center", rows, self.page.table.viewport().mapToGlobal(pos))

    def pane_menu(self, pos):
        rows = self.pane.selected_rows()
        if rows:
            self.song_menu("pane", rows, self.pane.view.viewport().mapToGlobal(pos))

    def playlist_actions(self, playlist, menu, header=False):
        owned, editable = self.sidebar_model.owned(playlist), self.sidebar_model.editable(playlist)
        if editable:
            menu.addAction(Action("Show in Add songs", triggered=lambda: self.show_in_pane(("playlist", playlist["id"]))))
            menu.addSeparator()
        if owned and not header:
            menu.addAction(Action("Rename", triggered=lambda: self.edit_details(playlist, full=False)))
            menu.addAction(Action("Edit details", triggered=lambda: self.edit_details(playlist)))
        if owned:
            menu.addAction(Action("Make a cover...", triggered=lambda: self.change_cover(playlist)))
        if editable:
            menu.addAction(Action("Export CSV", triggered=lambda: self.export_csv(playlist)))
            menu.addAction(Action("Split", triggered=lambda: self.split(playlist)))
        if not editable and not header:
            menu.addAction(Action("OPEN SPOTIFY", triggered=lambda: QDesktopServices.openUrl(
                QUrl(f"{OPEN_URL}/playlist/{playlist['id']}"))))
        menu.addSeparator()
        menu.addAction(Action("Delete" if owned else "Remove from library",
                              triggered=lambda: self.delete_playlist(playlist)))

    def sidebar_menu(self, pos):
        view = self.sidebar.view
        index = view.indexAt(pos)
        if not index.isValid():
            return
        kind, value = index.data(KIND_ROLE), index.data(ROLE.UserRole)
        chosen = self.selected_playlists()
        if kind == "playlist" and len(chosen) > 1 and view.selectionModel().isSelected(index):
            self.batch_menu(chosen, view.viewport().mapToGlobal(pos))
            return
        menu = RoundMenu(parent=self)
        if kind == "playlist":
            self.playlist_actions(value, menu)
        elif kind == "library":
            menu.addAction(Action("Show in Add songs", triggered=lambda: self.show_in_pane(
                ("top", self.store.get("top_range", "short_term")) if value == TOP else ("library", value))))
            menu.addAction(Action("Save as playlist", triggered=lambda: self.save_library_from_sidebar(value)))
            if value == LIKED:
                menu.addAction(Action("OPEN SPOTIFY", triggered=lambda: QDesktopServices.openUrl(
                    QUrl(f"{OPEN_URL}/collection/tracks"))))
        else:
            return
        menu.exec(view.viewport().mapToGlobal(pos))

    def save_library_from_sidebar(self, key):
        if self.library != key:
            self.open_source("library", key)
        self.save_library(key)

    def header_menu(self):
        menu = RoundMenu(parent=self)
        for widget in self.page.overflow:
            menu.addAction(Action(widget.text(), triggered=lambda _=False, w=widget: w.click()))
        if self.page.overflow:
            menu.addSeparator()
        if self.source:
            self.playlist_actions(self.source, menu, header=True)
        elif self.library:
            key = ("top", self.store.get("top_range", "short_term")) if self.library == TOP else ("library", self.library)
            menu.addAction(Action("Show in Add songs", triggered=lambda: self.show_in_pane(key)))
        else:
            return
        button = self.page.more
        menu.exec(button.mapToGlobal(button.rect().bottomLeft()))

    def notify(self, text, can_undo=False, info=False):
        self.last_notice = text
        self.close_notice()
        if not text:
            return
        bar = InfoBar(InfoBarIcon.INFORMATION if info else InfoBarIcon.SUCCESS, "", text, isClosable=True,
                      duration=8000 if can_undo else 4000, position=InfoBarPosition.BOTTOM, parent=self.page.body)
        if can_undo:
            button = PushButton("Undo")
            button.clicked.connect(self.undo)
            bar.addWidget(button)
        bar.show()
        self.notice_bar = bar

    def close_notice(self):
        bar, self.notice_bar = self.notice_bar, None
        if bar is not None:
            try:
                bar.close()
            except RuntimeError:
                pass

    def new_menu(self):
        menu = RoundMenu(parent=self)
        menu.addAction(Action("New playlist", triggered=lambda: self.new_playlist()))
        menu.addSeparator()
        menu.addAction(Action("Merge playlists...", triggered=lambda: self.merge()))
        menu.addAction(Action("Import a pasted list...", triggered=self.import_paste))
        menu.addAction(Action("Import CSV...", triggered=self.import_csv))
        button = self.sidebar.new
        menu.exec(button.mapToGlobal(button.rect().bottomLeft()))

    def open_spotify_app(self):
        if not QDesktopServices.openUrl(QUrl("spotify:")):
            QDesktopServices.openUrl(QUrl(OPEN_URL))

    def check_client(self, client_id):
        self.jobs.submit(lambda: self.api.check_client(client_id),
                         lambda ok: self.connect_page.checked(client_id, ok),
                         lambda error: self.connect_page.checked(client_id, None), priority=0)

    def play_all(self):
        table = self.page.table
        rows = table.selected_rows()
        if not rows:
            rows = [self.proxy.mapToSource(self.proxy.index(i, 0)).row() for i in range(self.proxy.rowCount())]
        start = next((row for row in rows if addable(self.song_model.songs[row] or {"uri": ""})), None)
        if start is not None:
            self.play_from("center", start)
        elif self.source:
            body = {"context_uri": f"spotify:playlist:{self.source['id']}"}
            self.jobs.submit(lambda: self.api.play(body), lambda _: self.schedule_player(900), priority=0)

    def schedule_player(self, delay):
        if self.stack.currentWidget() is self.main:
            self.player_timer.start(max(100, int(delay)))

    def stop_player(self):
        self.player_timer.stop()
        self.tick_timer.stop()
        self.playback = self.player_song = self.player_images = None
        self.player.show_view(None)

    def poll_player(self):
        if self.stack.currentWidget() is not self.main or self.offline or self.player_polling:
            return
        if self.isMinimized():
            return
        self.player_polling = True
        self.polled = time.monotonic()
        epoch = self.player_epoch
        self.jobs.submit(self.api.playback, lambda state: self.on_playback(epoch, state), self.playback_failed,
                         priority=1)

    def on_playback(self, epoch, state):
        self.player_polling = False
        if self.stack.currentWidget() is not self.main:
            return
        if epoch != self.player_epoch:
            self.schedule_player(300)
            return
        self.playback = state if state and state.get("device") else None
        self.playback_clock = time.monotonic()
        self.show_playback()
        self.schedule_player(self.next_poll())

    def playback_failed(self, error):
        self.player_polling = False
        reason = getattr(error, "reason", "")
        if reason in ("AUTH", "OFFLINE"):
            self.show_error(error)
        self.schedule_player(PLAYER_QUOTA_POLL if reason == "QUOTA_EXCEEDED" else PLAYER_IDLE_POLL)

    def next_poll(self):
        if not self.isActiveWindow():
            return PLAYER_AWAY_POLL
        state = self.playback
        if not state or not state.get("is_playing"):
            return PLAYER_IDLE_POLL
        remaining = self.track_length() - self.track_progress()
        return min(PLAYER_POLL, remaining + 800) if remaining > 0 else PLAYER_POLL

    def track_length(self):
        item = (self.playback or {}).get("item") or {}
        return item.get("duration_ms") or 0

    def track_progress(self):
        state = self.playback or {}
        progress = state.get("progress_ms") or 0
        if state.get("is_playing"):
            progress += int((time.monotonic() - self.playback_clock) * 1000)
        return min(progress, self.track_length()) if self.track_length() else progress

    def freeze_progress(self):
        if self.playback:
            self.playback["progress_ms"] = self.track_progress()
            self.playback_clock = time.monotonic()

    def show_playback(self):
        state = self.playback
        item = (state or {}).get("item")
        if not state or not item:
            self.player_song = self.player_images = None
            self.tick_timer.stop()
            self.player.show_view(None)
            return
        if item.get("type") == "episode":
            song = None
            title, subtitle = item.get("name") or "", (item.get("show") or {}).get("name") or ""
            images = sorted([image.get("width") or 0, image["url"]] for image in item.get("images") or []
                            if image and image.get("url"))
        else:
            song = song_from_item(item)
            title, subtitle, images = song["name"], ", ".join(song["artists"]), song["images"]
        self.player_song = song if song and addable(song) else None
        uri = item.get("uri") or ""
        device = state.get("device") or {}
        volume = device.get("volume_percent")
        self.player.show_view({
            "title": title, "subtitle": subtitle, "link": song_link({"uri": uri}),
            "duration": self.track_length(), "progress": self.track_progress(),
            "playing": bool(state.get("is_playing")), "shuffle": bool(state.get("shuffle_state")),
            "repeat": state.get("repeat_state") or "off", "device": device.get("name") or "a device",
            "volume": volume if device.get("supports_volume", True) and volume is not None else None,
            "disallows": (state.get("actions") or {}).get("disallows") or {},
            "can_save": bool(self.player_song), "liked": self.liked.get(uri) if self.player_song else False})
        pixmap = self.art.pixmap(images, PLAYER_ART, 0) if images else None
        self.player.set_cover(pixmap)
        self.player_images = images if images and not pixmap else None
        if self.player_song and uri not in self.liked:
            def known(status, uri=uri):
                self.liked[uri] = bool(status and status[0])
                if self.player_song and self.player_song["uri"] == uri:
                    self.player.set_liked(self.liked[uri])
            self.jobs.submit(lambda: self.api.liked_status([uri]), known, lambda error: None, priority=4)
        if state.get("is_playing"):
            self.tick_timer.start()
        else:
            self.tick_timer.stop()

    def tick_player(self):
        state = self.playback
        if not state or not state.get("is_playing"):
            self.tick_timer.stop()
            return
        length = self.track_length()
        self.player.set_progress(self.track_progress(), length)
        overdue = length and (state.get("progress_ms") or 0) + (time.monotonic() - self.playback_clock) * 1000 > length + 1500
        if overdue and not self.player_polling and time.monotonic() - self.polled > 3:
            self.poll_player()

    def player_do(self, run):
        self.player_epoch += 1
        self.jobs.submit(run, lambda _: self.schedule_player(800), self.player_failed, priority=0)

    def player_failed(self, error):
        self.show_error(error)
        self.schedule_player(400)

    def toggle_playback(self):
        state = self.playback
        if not state:
            return
        playing = bool(state.get("is_playing"))
        self.freeze_progress()
        state["is_playing"] = not playing
        self.show_playback()
        self.player_do(self.api.pause if playing else self.api.resume)

    def seek_to(self, position):
        if not self.playback:
            return
        self.playback["progress_ms"] = position
        self.playback_clock = time.monotonic()
        self.show_playback()
        self.player_do(lambda: self.api.seek(position))

    def toggle_shuffle(self):
        if not self.playback:
            return
        on = not self.playback.get("shuffle_state")
        self.playback["shuffle_state"] = on
        self.show_playback()
        self.player_do(lambda: self.api.shuffle(on))

    def cycle_repeat(self):
        if not self.playback:
            return
        modes = ["off", "context", "track"]
        mode = modes[(modes.index(self.playback.get("repeat_state") or "off") + 1) % 3]
        self.playback["repeat_state"] = mode
        self.show_playback()
        self.player_do(lambda: self.api.repeat(mode))

    def change_volume(self, volume):
        device = (self.playback or {}).get("device")
        if not device:
            return
        device["volume_percent"] = volume
        self.player.set_volume(volume)
        self.pending_volume = volume
        self.volume_timer.start()

    def send_volume(self):
        volume, self.pending_volume = self.pending_volume, None
        if volume is not None:
            self.player_do(lambda: self.api.volume(volume))

    def toggle_mute(self):
        device = (self.playback or {}).get("device") or {}
        volume = device.get("volume_percent") or 0
        if volume > 0:
            self.unmute_volume = volume
            self.change_volume(0)
        else:
            self.change_volume(self.unmute_volume or 50)

    def like_playing(self):
        song = self.player_song
        if not song:
            return
        liked = not self.liked.get(song["uri"], False)
        self.set_liked([song], liked)
        self.player.set_liked(self.liked.get(song["uri"], False))

    def add_playing_menu(self):
        song = self.player_song
        if not song:
            return
        menu = self.playlist_submenu("", self, lambda p: self.add_songs(p, [song]),
                                     lambda: self.new_playlist([song]), None, lambda: self.add_to_many([song]))
        button = self.player.add
        menu.exec(button.mapToGlobal(button.rect().topLeft()), aniType=MenuAnimationType.PULL_UP)

    def device_menu(self):
        playing = bool((self.playback or {}).get("is_playing"))

        def show(devices):
            menu = RoundMenu(parent=self)
            if not devices:
                empty = Action("No devices found. Open Spotify on a phone, computer or speaker.")
                empty.setEnabled(False)
                menu.addAction(empty)
            for device in devices:
                action = Action(device.get("name") or "Unknown device",
                                triggered=lambda _=False, d=device: self.player_do(
                                    lambda: self.api.transfer(d["id"], playing)))
                action.setCheckable(True)
                action.setChecked(bool(device.get("is_active")))
                action.setEnabled(bool(device.get("id")) and not device.get("is_restricted"))
                menu.addAction(action)
            menu.addSeparator()
            menu.addAction(Action("Open Spotify", triggered=self.open_spotify_app))
            button = self.player.device
            menu.exec(button.mapToGlobal(button.rect().topLeft()), aniType=MenuAnimationType.PULL_UP)

        self.jobs.submit(self.api.devices, show, self.player_failed, priority=0)

    def show_error(self, error, auth_page=True):
        reason = getattr(error, "reason", "")
        if reason == "SKIPPED":
            return
        if reason == "AUTH" and auth_page:
            self.show_connect(str(error))
            return
        if reason == "OFFLINE" and auth_page:
            self.go_offline()
            return
        text = str(error) if isinstance(error, ApiError) else f"Something went wrong: {error}"
        InfoBar.error("", text, duration=8000, position=InfoBarPosition.TOP, parent=self)

    def show_notice(self, text):
        InfoBar.info("", text, duration=4000, position=InfoBarPosition.BOTTOM, parent=self)

    def go_offline(self):
        if self.offline:
            return
        self.offline = True
        self.offline_bar = InfoBar.warning("", MSG_OFFLINE_BANNER, isClosable=False, duration=-1,
                                           position=InfoBarPosition.TOP, parent=self)
        self.retry_timer.start()

    def retry_connection(self):
        self.jobs.submit(self.api.me, self.back_online,
                         lambda error: self.show_error(error) if getattr(error, "reason", "") == "AUTH" else None,
                         priority=0)

    def back_online(self, me):
        if not self.offline:
            return
        self.offline = False
        self.retry_timer.stop()
        if self.offline_bar:
            self.offline_bar.close()
            self.offline_bar = None
        self.art.broken.clear()
        self.on_me(me)
        self.refresh_library()
        self.schedule_player(500)
        if self.source_key and not self.feed.complete:
            self.open_source(self.source_key[0], self.source or self.library, force=True)
        if self.pane_key and self.pane_key[0] != "search" and not self.pane_feed.complete:
            self.pick_source(force=True)


INSTANCE_NAME = "SimplePlaylistManager-" + hashlib.sha256(str(Path.home()).encode("utf-8")).hexdigest()[:16]
instance_mutex = None


def claim_instance(name=INSTANCE_NAME):
    global instance_mutex
    if sys.platform != "win32":
        return True
    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel32.CreateMutexW.restype = ctypes.c_void_p
    kernel32.CreateMutexW.argtypes = (ctypes.c_void_p, ctypes.c_int, ctypes.c_wchar_p)
    handle = kernel32.CreateMutexW(None, False, f"Local\\{name}")
    already = ctypes.get_last_error() == 183
    if not handle:
        return True
    instance_mutex = handle
    return not already


def notify_instance(name=INSTANCE_NAME, wait=3.0):
    if sys.platform == "win32":
        ctypes.windll.user32.AllowSetForegroundWindow(-1)
    deadline = time.monotonic() + wait
    while True:
        client = QLocalSocket()
        client.connectToServer(name)
        if client.waitForConnected(300):
            client.write(b"show")
            client.waitForBytesWritten(300)
            client.disconnectFromServer()
            return True
        if time.monotonic() >= deadline:
            return False
        time.sleep(0.1)


def serve_instance(window, name=INSTANCE_NAME):
    server = QLocalServer(window)
    server.setSocketOptions(QLocalServer.SocketOption.UserAccessOption)
    if not server.listen(name):
        QLocalServer.removeServer(name)
        if not server.listen(name):
            return None

    def accept():
        while server.hasPendingConnections():
            connection = server.nextPendingConnection()
            connection.disconnected.connect(connection.deleteLater)
        window.bring_to_front()

    server.newConnection.connect(accept)
    return server


def apply_accent():
    color = QApplication.palette().color(QPalette.ColorRole.Accent)
    if color.isValid():
        setThemeColor(color)


def main():
    if "--mcp" in sys.argv[1:]:
        mcp_control.run_mcp_stdio(APP_NAME, Path(__file__).resolve())
        return
    if sys.platform == "win32":
        ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("peeksxx.SimplePlaylistManager")
    app = QApplication(sys.argv)
    if not claim_instance():
        notify_instance()
        return
    app.setApplicationName(APP_NAME)
    setTheme(Theme.AUTO)
    apply_accent()
    app.styleHints().colorSchemeChanged.connect(lambda _: QTimer.singleShot(0, apply_accent))
    store = Store()
    window = MainWindow(store, Api(Auth(store)), Jobs())
    window.instance_server = serve_instance(window)
    window.show()
    window.start()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
