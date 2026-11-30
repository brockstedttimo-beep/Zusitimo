@echo off
chcp 65001 >nul
title Zusi-Tacho als EXE erstellen
cd /d "%~dp0"

echo ============================================
echo   Zusi-Tacho  -^>  dist\ZusiTacho\ZusiTacho.exe
echo ============================================
echo.
echo Hinweis: Gebaut wird als Ordner (--onedir) statt als einzelne EXE.
echo Das loest deutlich seltener Fehlalarme in Virenscannern aus
echo (z. B. Defender "Trojan:Win32/Bearfoos.B!ml").
echo Weitergeben: den kompletten Ordner dist\ZusiTacho (z. B. als ZIP).
echo.

where python >nul 2>nul
if errorlevel 1 (
    echo FEHLER: Python wurde nicht gefunden.
    echo Bitte Python von https://www.python.org installieren
    echo und beim Setup "Add python.exe to PATH" anhaken.
    pause
    exit /b 1
)

if not exist "zusi_tacho.py" (
    echo FEHLER: zusi_tacho.py liegt nicht im selben Ordner wie diese Datei.
    pause
    exit /b 1
)

if not exist "version_info.txt" (
    echo FEHLER: version_info.txt liegt nicht im selben Ordner wie diese Datei.
    pause
    exit /b 1
)

echo [1/3] PyInstaller installieren / aktualisieren ...
python -m pip install --upgrade pyinstaller
if errorlevel 1 (
    echo FEHLER: PyInstaller konnte nicht installiert werden.
    pause
    exit /b 1
)

echo.
echo [2/3] EXE bauen (Ordner-Variante, ohne UPX, mit Versionsinfo) ...
set ICON=
if exist "zusi_tacho.ico" set ICON=--icon zusi_tacho.ico
python -m PyInstaller --onedir --windowed --clean --noconfirm --noupx ^
    --name ZusiTacho --version-file version_info.txt %ICON% zusi_tacho.py
if errorlevel 1 (
    echo FEHLER beim Erstellen der EXE.
    pause
    exit /b 1
)

echo.
echo [3/3] Pruefsumme (SHA-256) erstellen ...
certutil -hashfile "dist\ZusiTacho\ZusiTacho.exe" SHA256 > "dist\ZusiTacho\ZusiTacho.exe.sha256.txt"
type "dist\ZusiTacho\ZusiTacho.exe.sha256.txt"

echo.
echo ============================================
echo   Fertig:  dist\ZusiTacho\ZusiTacho.exe
echo   Den ganzen Ordner dist\ZusiTacho weitergeben.
echo.
echo   Meldet Defender trotzdem etwas, die EXE als
echo   Fehlalarm einreichen (kostenlos):
echo   https://www.microsoft.com/wdsi/filesubmission
echo ============================================
explorer dist
pause
