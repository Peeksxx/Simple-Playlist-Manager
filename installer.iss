[Setup]
AppId={{40F14268-C8C5-4802-8A8C-333209CB84F0}
AppName=Simple Playlist Manager
AppVersion={#AppVersion}
AppVerName=Simple Playlist Manager {#AppVersion}
AppPublisher=peeksxx
AppPublisherURL=https://github.com/Peeksxx/Simple-Playlist-Manager
AppSupportURL=https://github.com/Peeksxx/Simple-Playlist-Manager/issues
AppUpdatesURL=https://github.com/Peeksxx/Simple-Playlist-Manager/releases
DefaultDirName={autopf}\Simple Playlist Manager
DisableProgramGroupPage=yes
PrivilegesRequired=admin
PrivilegesRequiredOverridesAllowed=dialog
ArchitecturesAllowed=x64compatible
ArchitecturesInstallIn64BitMode=x64compatible
CloseApplications=yes
OutputDir=dist
OutputBaseFilename=Simple-Playlist-Manager-Setup-{#AppVersion}
SetupIconFile=assets\icon.ico
UninstallDisplayIcon={app}\Simple Playlist Manager.exe
UninstallDisplayName=Simple Playlist Manager
Compression=lzma2/max
SolidCompression=yes
WizardStyle=modern

[Tasks]
Name: "desktopicon"; Description: "{cm:CreateDesktopIcon}"; GroupDescription: "{cm:AdditionalIcons}"; Flags: unchecked

[InstallDelete]
Type: filesandordirs; Name: "{app}\_internal"

[Files]
Source: "dist\Simple Playlist Manager\*"; DestDir: "{app}"; Flags: ignoreversion recursesubdirs createallsubdirs

[Icons]
Name: "{autoprograms}\Simple Playlist Manager"; Filename: "{app}\Simple Playlist Manager.exe"; AppUserModelID: "peeksxx.SimplePlaylistManager"
Name: "{autodesktop}\Simple Playlist Manager"; Filename: "{app}\Simple Playlist Manager.exe"; AppUserModelID: "peeksxx.SimplePlaylistManager"; Tasks: desktopicon

[Run]
Filename: "{app}\Simple Playlist Manager.exe"; Description: "{cm:LaunchProgram,Simple Playlist Manager}"; Flags: nowait postinstall skipifsilent
