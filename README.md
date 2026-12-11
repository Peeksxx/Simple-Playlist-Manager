# Simple Playlist Manager

A simple Windows desktop app for creating, editing and organizing your Spotify playlists.

![Simple Playlist Manager](docs/screenshot.png)

## Features

- **Clear layout.** Your playlists are on the left and the open playlist is in the middle, with its commands above it and actions for selected songs below it. The right panel has two tabs, Add songs and Details.
- **Add songs from anywhere.** The Add songs tab pulls from Spotify search, Liked Songs, Top tracks, Recently played or any of your other playlists. Press +, drag songs across, or select several and add them in one go.
- **Details.** Select a song to see its length, release date, track number, album type, label, ISRC, when it was added, and which of your other playlists already have it. Select several songs to see their total length and date range.
- **Now playing bar.** See what Spotify is playing on any of your devices. Play, pause, skip, seek, shuffle, repeat, change the volume or the device, like the song, or add it to a playlist.
- **Cover editor.** Make a playlist cover from a template, a color or gradient, or your own photo, then add text and simple shapes.
- **Playlist editing.** Create, rename, write a description, switch between public, private and collaborative, change the cover, and delete.
- **Song editing.** Add, remove, move and copy songs. Drag to reorder. Multi-select with Ctrl and Shift.
- **Batch actions.** Add songs to several playlists at once, skipping songs a playlist already has. Select several playlists in the sidebar to merge them, export them as CSV files, change their privacy or delete them.
- **Sort and save.** Preview a sort by title, artist, album, date added, length or release date, then save it to Spotify. Songs keep their Date added.
- **Find duplicates** by exact song, by ISRC, or by the same title and artist. Choose which copy to keep.
- **Merge and split** playlists.
- **Import** a pasted "Artist - Title" list or a CSV file, with a review step for songs it isn't sure about. **Export** any playlist to CSV.
- **Save Liked Songs, Top tracks or Recently played** as a new playlist.
- **Play and queue** songs on whichever device has Spotify open.
- **Undo** for every change, with Ctrl+Z or the Undo button on the notice that confirms it.
- **Fast on big libraries.** Lists fill in progressively, your library is cached between runs, and only changed playlists are downloaded again.
- **Stays in sync.** Changes made in other Spotify apps show up when you switch back to the window, or right away with F5.
- Follows the Windows light or dark theme and accent color.
- **AI control (MCP).** Off until you turn it on in Account > AI control (MCP). Includes a local MCP server on `127.0.0.1` protected by a 256-bit Bearer token stored in Windows Credential Manager, plus a `--mcp` stdio bridge. Every AI action is rendered inside the window with a lively Bezier mouse cursor that drags songs, clicks controls, pops in when an AI connects, and pops away when idle.

Shortcuts: Ctrl+N new playlist, F2 rename, Delete remove songs (or delete the selected playlists in the sidebar), Ctrl+Z undo, Ctrl+F filter the playlist, Ctrl+Shift+F search Spotify, Ctrl+I switch between Add songs and Details, Ctrl+Shift+M AI control settings, Esc stop AI mouse, Ctrl+A select all, Alt+Up and Alt+Down move songs, Enter play, F5 refresh.

## Requirements

- Windows 10 or 11
- Spotify Premium

## Download

1. Open the [Releases](https://github.com/Peeksxx/Simple-Playlist-Manager/releases) page and download the latest `Simple-Playlist-Manager-Setup-....exe`.
2. Run it. It installs to Program Files and adds Simple Playlist Manager to the Start menu. If you don't have admin rights, choose **Install for me only**.
3. The installer isn't code signed, so Windows SmartScreen may warn you the first time. Click **More info**, then **Run anyway**.

To uninstall, open **Settings > Apps > Installed apps**, find Simple Playlist Manager and choose **Uninstall**. Your settings and cache stay in `%APPDATA%\Simple Playlist Manager`, so delete that folder if you want them gone. To remove your saved Spotify login too, choose **Sign out** in the app before uninstalling.

## Connect your Spotify account

Spotify only lets apps like this one connect through a developer app that you create yourself. It's free, takes about two minutes, and the app walks you through it with a copy button for every value.

1. **Open the dashboard.** Go to [developer.spotify.com/dashboard](https://developer.spotify.com/dashboard) and log in.
2. **Create an app.** Click Create app. Use any name and description, but the name can't include "Spotify". Add the redirect URI `http://127.0.0.1:43819/callback` exactly, tick "Web API", accept the terms, and save.
3. **Copy the Client ID.** It's on the app's settings page. When you switch back to Simple Playlist Manager it fills in by itself, and the app checks it with Spotify right away.
4. **Connect.** Press Connect. Your browser opens. Approve, and you're done.

If the browser says "INVALID_CLIENT: Invalid redirect URI", the redirect URI is missing from your developer app or doesn't match exactly.

If Spotify refuses requests after connecting, open User Management in your developer app and add the email of your Spotify account.

## Run from source

Needs Python 3.12 or newer.

```
pip install -r requirements.txt
python simple_playlist_manager.py
```

## Limits

- You can only edit playlists you own or collaborate on. Followed playlists show their details but not their songs, because Spotify doesn't share them.
- No BPM, energy or recommendation features, because Spotify removed them from its API.
- Search loads 10 songs at a time.
- Spotify doesn't share playlist folders with other apps, so folders can't be shown or made here. The Folders button opens Spotify, where you can make them. Playlists inside folders still show up.
- The now playing bar checks Spotify every 15 seconds while a song plays, and less often when the window is in the background, to stay within Spotify's daily request limit for developer apps. Playback controls need Spotify Premium.
- Up to 5 Spotify accounts can use one developer app.
- Undoing a removal puts the songs back with today's Date added. Spotify doesn't allow setting it.
- Before each change, the app checks that the playlist still matches what you see, and reloads it if it was edited somewhere else. Spotify reports some edits up to a minute late, so for playlists over 200 songs a reorder made in another app in the last minute can be missed. If that happens, Undo puts things back.

## Privacy

- Everything stays on your PC. The app only talks to Spotify, and the optional MCP server only accepts authenticated local connections on `127.0.0.1`.
- Your Spotify login and MCP token are stored in Windows Credential Manager. The cache and settings are in `%APPDATA%\Simple Playlist Manager`.
- There are no servers of ours.

## License

GPL-3.0. See [LICENSE](LICENSE).

## Disclaimer

Not affiliated with or endorsed by Spotify. Spotify is a trademark of Spotify AB.

Made by peeksxx
