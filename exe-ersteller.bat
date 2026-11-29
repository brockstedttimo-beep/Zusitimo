@echo off
chcp 65001 >nul
title Zusi-Tacho als EXE erstellen
cd /d "%~dp0"

echo ============================================
echo   Zusi-Tacho  -^>  dist\ZusiTacho\ZusiTacho.exe
echo ============================================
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

echo [1/2] PyInstaller installieren / aktualisieren ...
python -m pip install --upgrade pyinstaller
if errorlevel 1 (
    echo FEHLER: PyInstaller konnte nicht installiert werden.
    pause
    exit /b 1
)

echo.
echo [2/2] Programmordner und EXE bauen ...
python -m PyInstaller --onedir --windowed --clean --noupx --name ZusiTacho zusi_tacho.py
if errorlevel 1 (
    echo FEHLER beim Erstellen der EXE.
    pause
    exit /b 1
)

echo.
echo ============================================
echo   Fertig:  dist\ZusiTacho\ZusiTacho.exe
echo ============================================
explorer dist\ZusiTacho
pause