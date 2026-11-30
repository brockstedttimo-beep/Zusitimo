#!/usr/bin/env python3
# -*- coding: utf-8 -*-
# ==============================================================================
# Urheberrecht & Nutzungsbedingungen
# Copyright (c) 2026 Timo Brockstedt
# ==============================================================================
#
# 1. Urheberrecht:
#    Alle Rechte an diesem Programm und dem Quellcode liegen bei Timo Brockstedt.
#    Dieser Hinweis muss bei jeder Weitergabe vollständig erhalten bleiben.
#
# 2. Private Nutzung & Weitergabe:
#    - Die private Nutzung sowie eigene Anpassungen des Codes sind erlaubt.
#    - Angepasste oder erweiterte Versionen dürfen ausschließlich kostenlos
#      und nur unter exakt diesen Nutzungsbedingungen innerhalb der
#      Zusi-Community weitergegeben werden.
#
# 3. Verbot kommerzieller Nutzung:
#    Jegliche kommerzielle Nutzung, Verwertung oder der Verkauf dieses Codes
#    oder von Teilen davon ist ausdrücklich untersagt.
#
## ==============================================================================
# VERBINDLICHE QUELLCODE-OFFENLEGUNG BEI ÄNDERUNG UND WEITERGABE
# 4. Zwingende Offenlegung: Wird dieser Python-Code ganz oder teilweise
#    verändert, erweitert oder in eine ausführbare Datei (insbesondere .exe)
#    verpackt und der Öffentlichkeit zugänglich gemacht, muss der vollständige,
#    aktuelle Python-Quellcode in jedem Fall ebenfalls öffentlich bereitgestellt
#    werden.
# 5. Keine Ausnahme durch Packaging oder .exe: Das Erstellen einer .exe-Datei,
#    eines Bundles oder einer sonstigen komprimierten bzw. ausführbaren Form
#    hebt diese Pflicht nicht auf.
# 6. Form und Bereitstellung: Der Quellcode muss im lesbaren, bearbeitbaren
#    .py-Format (inklusive aller geänderten und neu hinzugefügten Skripte) frei
#    und ohne unzumutbare Hürden zugänglich sein, sobald das Programm oder die
#    .exe-Datei öffentlich bereitgestellt wird.
#
# ==============================================================================
# 7. Haftungsausschluss:
#    Die Nutzung des Codes erfolgt auf eigene Gefahr. Für Schäden, Fehler oder
#    Schadcode, die durch Veränderungen Dritter entstehen, übernimmt der Autor
#    keinerlei Verantwortung und Haftung.
# ==============================================================================

"""
Zusi 3 Geschwindigkeitsanzeige (TCP) – Version 6.4

Zeigt live aus Zusi 3 an:
  * gefahrene Geschwindigkeit, Streckenkilometer, Zusi-Uhrzeit
  * erlaubte Geschwindigkeit nach Rangfolge:
      1. aktives Zugsicherungssystem (LZB/ETCS-Führung, PZB-Überwachung)
      2. Signalgeschwindigkeit (zuletzt passiertes Hauptsignal)
      3. Höchstgeschwindigkeit laut Buchfahrplan
      4. Streckenhöchstgeschwindigkeit (nur wenn nichts davon greift)
  * Grund einer Zwangsbremsung
  * nächste zu erwartende Geschwindigkeit (2 km), Halt (3 km) mit Meter-Countdown
  * Haupt- und Vorsignal (Ks, H/V Licht, Form, Hl) – abgeleitet

Nur Python-Standardbibliothek (tkinter, socket, struct, threading, xml, json).
Start:  python zusi_tacho.py        (Zusi-TCP-Server, Standard-Port 1436)
"""

import csv
import math
import queue
import re
import zlib
import socket
import struct
import threading
import time
import xml.etree.ElementTree as ET

try:                       # GUI-Teil ist optional (z. B. für Tests ohne Tk)
    import tkinter as tk
    from tkinter import ttk
except ImportError:        # pragma: no cover
    tk = ttk = None

# ==========================================================================
# Konfiguration
# ==========================================================================
DEFAULT_HOST = "127.0.0.1"
DEFAULT_PORT = 1436
CLIENT_NAME = "Python Zusi-Tacho"
CLIENT_VERSION = "6.7"

VORSCHAU_SPEED_M = 2000     # Vorschau nächste Geschwindigkeit
VORSCHAU_HALT_M = 3000      # Vorschau nächster Halt

# Führerstandsanzeigen-IDs (Zusi-3-TCP-Protokoll, Fahrpult)
ID_GESCHWINDIGKEIT = 0x0001          # Single m/s
ID_UHR_STUNDE = 0x0010               # Single (Zeigerstellung)
ID_UHR_MINUTE = 0x0011
ID_UHR_SEKUNDE = 0x0012
ID_GESAMTWEG = 0x0019                # Single m  (zurückgelegter Gesamtweg)
ID_UHRZEIT_DIGITAL = 0x0023          # Single 0..1 = 0:00..24:00
ID_DATUM = 0x004B                    # Single Tage seit 30.12.1899
ID_STRECKEN_VMAX = 0x004D            # Single m/s
ID_KM = 0x0061                       # Single km (Kilometrierung Zugspitze)
ID_STATUS_SIFA = 0x0064              # Knoten
ID_STATUS_ZUGBEEINFLUSSUNG = 0x0065  # Knoten
ID_STATUS_SIGNALE = 0x00B4           # Knoten (Aufbau wird automatisch erkannt)

FTD_IDS = (ID_GESCHWINDIGKEIT, ID_UHR_STUNDE, ID_UHR_MINUTE, ID_UHR_SEKUNDE,
           ID_GESAMTWEG, ID_UHRZEIT_DIGITAL, ID_DATUM, ID_STRECKEN_VMAX, ID_KM,
           ID_STATUS_SIFA, ID_STATUS_ZUGBEEINFLUSSUNG, ID_STATUS_SIGNALE)

# Programmdaten: 1 Zugdatei, 2 Zugnummer, 3 Ladepause, 4 Buchfahrplan (XML)
# 0x0014 = La-Rohdatei (XML), 0x0015 = Streckennummerndatei (XML) – Test für La-Vorschau
PROG_IDS = (0x0001, 0x0002, 0x0003, 0x0004, 0x0014, 0x0015)

# Einstellungen werden neben dem Programm gespeichert
import json as _json
import os as _os
import sys as _sys
KONFIG_DATEI = _os.path.join(
    _os.path.dirname(_sys.executable if getattr(_sys, "frozen", False)
                     else _os.path.abspath(__file__)), "zusi_tacho_config.json")

ZWANGSBREMSUNG_GRUND = {
    1: "Wachsam", 2: "1000 Hz", 3: "500 Hz", 4: "2000 Hz",
    5: "Kein Halt nach Befreiung aus Zwangsbremsung",
    6: "Fahrzeug-Vmax überschritten", 7: "Funktionsprüfung",
    8: "500 Hz nach Befreiung", 9: "LZB-Halt überfahren",
    10: "LZB-Rechnerausfall", 11: "LZB-Nothalt überfahren",
    12: "Übertragungsausfall in verdeckter Aufnahme",
}

# PZB 90: Zugart -> (Vmax, 1000 Hz, 500 Hz) in km/h
PZB_WERTE = {
    2: ("U", 105, 55, 40),
    3: ("M", 125, 70, 50),
    4: ("O", 165, 85, 65),
    5: ("S-Bahn", 165, 85, 65),   # vereinfachend wie O
}
PZB_RESTRIKTIV = 45
PZB_RESTRIKTIV_500 = 25
PZB_BEFEHL = 40

# PZB-90-Überwachungskurven
#   1000 Hz: zeitabhängig von V_start auf V_ende in T Sekunden, aktiv 1250 m
#   500 Hz:  wegabhängig von V_start auf V_ende in 153 m, aktiv 250 m
PZB_500_RAMPE = 153.0
# PZB-90-Startprogramm (Ril 483.0101): nach dem Einschalten bzw. nach einer
# Zwangsbremsung 45 km/h über 550 m, sofern nicht mit der Freitaste befreit
STARTPROG_M = 550.0
STARTPROG_V = 45
PZB_PLATEAU_S = 2.5          # 1000 Hz: Anfangsgeschwindigkeit wird 2,5 s gehalten
RESTR_V_KMH, RESTR_T_S = 10.0, 15.0   # < 10 km/h für 15 s -> restriktiv
KURVE_NACHLAUF_S = 5.0       # beendete Bremskurve noch kurz zeigen, dann ausblenden
BLINK_HALTE_S = 1.6          # so lange nach dem letzten Wechsel gilt ein Melder als blinkend
ZB_RESTR_M = 1250.0          # restriktive Überwachung nach Zwangsbremsung (ohne laufende Kurve)
# Zugartmelder: neue IDs (aus/an/blinkend) haben Vorrang vor den alten (aus/an)
ZUGART_LM_IDS = {"O": (0x0030, 0x0008), "M": (0x0031, 0x0007), "U": (0x0032, 0x0006)}
# Tastaturkommandos aus der Führerstandsbedienung (DATA_OPERATION 0x000B)
TASTE_KOMMANDOS = {0x33: "Wachsam", 0x35: "Frei", 0x37: "Befehl"}
PZB_VORSIGNAL_M = 1000.0   # Schätzmodus: Regelabstand Vorsignal (1000-Hz-Magnet)
PZB_500_VOR_M = 250.0      # Schätzmodus: 500-Hz-Magnet vor dem Hauptsignal
# Zusi-Attribute im Knoten "Indusi-Betriebsdaten" (0x0065/0x0003). Neuere Fahrzeuge
# senden die Melder als "aus/an/blinkend" unter anderen IDs.
PZB_LM_IDS = {"lm1000": (0x0005, 0x002F), "lm500": (0x000A, 0x0033), "befehl": (0x000B, 0x0034)}
PZB_ATTR_NAMEN = {
    0x0002: "(Zustand)", 0x0003: "(ZB-Grund)", 0x0005: "(LM 1000 Hz)", 0x0009: "(Hupe)",
    0x000A: "(LM 500 Hz)", 0x000B: "(LM Befehl)", 0x000C: "(Melderbild)",
    0x0017: "(LZB H)", 0x0018: "(LZB E40)", 0x0019: "(LZB Ende)", 0x001A: "(LZB B)",
    0x001B: "(LZB Ü)", 0x001C: "(LZB G)", 0x001E: "(LZB V40)", 0x001F: "(LZB S)",
    0x002C: "(1000 Hz erfolgt)", 0x002D: "(500 Hz erfolgt)", 0x002E: "(2000 Hz erfolgt)",
    0x002F: "(LM 1000 Hz)", 0x0030: "(LM O)", 0x0031: "(LM M)", 0x0032: "(LM U)",
    0x0033: "(LM 500 Hz)", 0x0034: "(LM Befehl)", 0x0038: "(LZB H)", 0x0039: "(LZB E40)",
    0x003A: "(LZB Ende)", 0x003B: "(LZB B)", 0x003C: "(LZB Ü)", 0x003D: "(LZB EL)",
    0x003E: "(LZB V40)", 0x003F: "(LZB S)",
}
ZB_RUECKRECHNUNG_S = 4.0       # PZB: 4 s Quittierzeit nach 1000-Hz-Magnet
PZB_FLAG_IDS = {"1000": 0x002C, "500": 0x002D, "2000": 0x002E}   # "Beeinflussung erfolgt"
ZUGART_NAME = {2: "U", 3: "M", 4: "O", 5: "S-Bahn"}

# --------------------------------------------------------------------------
# PZB-/Indusi-Bauarten (Werte nach Zusi-3-Dokumentation, Kap. 2.12.2 / 2.12.3)
#   art "kurve": 1000 Hz zeitabhängig linear (k1000: V_start, V_ende, T s),
#                500 Hz wegabhängig parabelförmig (k500: V_start, V_ende über rampe500 m)
#   art "punkt": nur Prüfungen an einzelnen Punkten
#                1000 Hz: Prüfung T s nach dem Magneten (p1000: V, T)
#                500 Hz:  Sofortprüfung am Magneten (p500: V)
#   art "weg":   PZ 80 der DR – rein wegabhängige Kurve von der Programm-
#                geschwindigkeit auf 60 km/h, 500 Hz: auf 40 km/h in 250 m
#   w1000/w500: Länge der Überwachung (m), befreien: ab hier Befreiung möglich (m)
#   gesichert:  False = einzelne Werte sind abgeleitet, bitte prüfen
# --------------------------------------------------------------------------
_K500_PZB = {2: (40, 25), 3: (50, 35), 4: (65, 45), 5: (65, 45)}
_I60_P500 = {2: 40, 3: 50, 4: 65, 5: 65}
PZB_SYSTEME = {
    "PZB 90": dict(
        art="kurve", restriktiv=True, vmax=True, gesichert=True,
        k1000={2: (105, 55, 38), 3: (125, 70, 29), 4: (165, 85, 23), 5: (165, 85, 23)},
        k500=_K500_PZB, w1000=1250.0, w500=250.0, befreien=700.0,
        start=True, plateau=PZB_PLATEAU_S,
        info="PZB 90 V1.6/2.0 (auch PZ 80 R, Trainguard Basic, EBICab)"),
    "PZB 90 V1.5": dict(
        art="kurve", restriktiv=True, vmax=True, gesichert=False,
        k1000={2: (105, 60, 34), 3: (125, 75, 26), 4: (165, 95, 20), 5: (165, 95, 20)},
        k500=_K500_PZB, w1000=1250.0, w500=250.0, befreien=700.0,
        start=True, plateau=PZB_PLATEAU_S,
        info="PZB 90 V1.5 – 1000-Hz-Kurven wie I 60 R (95/75/60 km/h)"),
    "PZB 90 S-Bahn": dict(
        art="kurve", restriktiv=False, vmax=True, gesichert=False,
        k1000={z: (100, 65, 18) for z in (2, 3, 4, 5)},
        k500={z: (50, 42) for z in (2, 3, 4, 5)}, rampe500=80.0,
        w1000=300.0, w500=250.0, befreien=None,
        info="PZB 90 S-Bahn Hamburg – 1000 Hz auf 65 km/h in 18 s, Ende nach 300 m; "
             "500 Hz 50 → 42 km/h in 80 m"),
    "I 60 R / I 80": dict(
        art="kurve", restriktiv=False, vmax=True, gesichert=False,
        k1000={2: (105, 60, 34), 3: (125, 75, 26), 4: (165, 95, 20), 5: (165, 95, 20)},
        k500=_K500_PZB, w1000=700.0, w500=250.0, befreien=None,
        info="I 60 R / I 80 – stetige Kurven auf 95/75/60 km/h, 700 m, ohne restriktiv"),
    "PZ 80 (DR)": dict(
        art="weg", restriktiv=False, vmax=True, gesichert=False,
        w1000=1400.0, w500=250.0, befreien=500.0,
        info="PZ 80 der DR – wegabhängige Kurve auf 60 km/h, 500 Hz auf 40 km/h"),
    "I 60": dict(
        art="punkt", restriktiv=False, vmax=False, gesichert=False,
        p1000={2: (60, 34), 3: (75, 26), 4: (95, 20), 5: (95, 20)}, p500=_I60_P500,
        w1000=1250.0, w500=250.0, befreien=None,
        info="I 60 – Prüfung nach 20 s auf 95/75/60 km/h, 500 Hz Sofortprüfung"),
    "I 60 DR": dict(
        art="punkt", restriktiv=False, vmax=False, gesichert=False,
        p1000={2: (50, 34), 3: (65, 26), 4: (90, 20), 5: (90, 20)}, p500=_I60_P500,
        w1000=1250.0, w500=250.0, befreien=None,
        info="I 60 DR – Punktprüfung auf 90/65/50 km/h"),
    "I 60 M": dict(
        art="punkt", restriktiv=False, vmax=False, gesichert=True,
        p1000={z: (25, 45) for z in (2, 3, 4, 5)}, p500={z: 10 for z in (2, 3, 4, 5)},
        w1000=1250.0, w500=250.0, befreien=None,
        info="I 60 M (Rangierloks) – 25 km/h nach 45 s, 500 Hz 10 km/h"),
    "PZB 60 (ÖBB)": dict(
        art="punkt", restriktiv=False, vmax=False, gesichert=False,
        p1000={2: (70, 26), 3: (70, 26), 4: (90, 20), 5: (90, 20)}, p500=_I60_P500,
        w1000=1250.0, w500=250.0, befreien=None,
        info="PZB 60 (ÖBB) – wie I 60, Prüfung auf 90/70 km/h, keine Zugart U"),
    "I 54": dict(
        art="punkt", restriktiv=False, vmax=False, gesichert=False,
        p1000={2: (60, 34), 3: (75, 26), 4: (95, 20), 5: (95, 20)}, p500=_I60_P500,
        w1000=1250.0, w500=250.0, befreien=None,
        info="I 54 – Prüfwerte wie I 60, Zugart fest eingestellt"),
}
PZB_SYSTEM_AUSWAHL = ["Automatisch"] + list(PZB_SYSTEME)
GLEIS_AUSWAHL = ["Automatisch", "Regelgleis", "Gegengleis"]
# Automatisch = nur wenn das Fahrzeug keine PZB-Daten liefert (z. B. ETCS mit PZB als STM)
PZB_SCHAETZEN_AUSWAHL = ["Automatisch", "Immer", "Aus"]
PZ80_VERZ = 0.556          # m/s² – ergibt Programm 12: 120 -> 60 km/h in 750 m
PZ80_ZIEL_1000, PZ80_ZIEL_500 = 60.0, 40.0


def pzb_system_erkennen(bauart):
    """Ordnet den von Zusi gemeldeten Bauart-Text einem System aus PZB_SYSTEME zu.
    Liefert (Systemname, erkannt: bool)."""
    if not bauart:
        return "PZB 90", False
    b = bauart.lower().replace(" ", "").replace("-", "").replace("_", "")
    if "pzb90" in b and ("sbahn" in b or "hamburg" in b):
        return "PZB 90 S-Bahn", True
    if any(x in b for x in ("pzb90", "trainguard", "ebicab", "pz80r", "pr80r")):
        if "pzb90" in b and ("1.5" in b or "1,5" in b or "v15" in b):
            return "PZB 90 V1.5", True
        return "PZB 90", True
    if "pz80" in b:
        return "PZ 80 (DR)", True
    if "i60r" in b or "i80" in b or "lzb80" in b:
        return "I 60 R / I 80", True
    if "i60dr" in b:
        return "I 60 DR", True
    if "i60m" in b:
        return "I 60 M", True
    if "pzb60" in b:
        return "PZB 60 (ÖBB)", True
    if "i60" in b:
        return "I 60", True
    if "i54" in b or "h54" in b:
        return "I 54", True
    return "PZB 90", False


def pzb_v500_parabel(va, ve, s, rampe):
    """500-Hz-Kurve: parabelförmig über den Weg (konstante Verzögerung)."""
    f = min(max(s, 0.0) / rampe, 1.0)
    return math.sqrt(max(ve * ve, va * va - (va * va - ve * ve) * f))


def pz80_v(v0, ziel, s):
    """PZ 80: wegabhängige Kurve von v0 auf ziel (km/h) mit fester Verzögerung."""
    v0_ms, ziel_ms = v0 / MS, ziel / MS
    return max(ziel, math.sqrt(max(0.0, v0_ms * v0_ms - 2 * PZ80_VERZ * max(s, 0.0))) * MS)


# Zugsicherungs-Zustände (IndusiZustand 0x0002), bei denen die PZB nicht überwacht
PZB_INAKTIV = (1, 2, 3)
ZB_BESTAETIGUNG_S = 2.5   # so lange muss eine Zwangsbremsmeldung anhalten
WACHSAM_FENSTER_S = 6.0   # Zeitfenster nach der PZB-Hupe für den Tastendruck          # aus / abgeschaltet-gestört / HL < 2,2 bar

# Signalgeschwindigkeit: Länge des Weichenbereichs hinter Ausfahr-/Zwischensignalen
WEICHENBEREICH_M = 300.0

ZUGSICHERUNG_TEXT = {
    1: "ausgeschaltet",
    2: "abgeschaltet / Störung",
    3: "HL-Druck < 2,2 bar",
    4: "Zugdateneingabe",
    5: "Normalbetrieb",
    6: "Funktionsprüfung",
}
LZB_TEXT = {
    0: "keine LZB-Führung", 1: "LZB-Führung", 2: "LZB-Nothalt",
    3: "LZB-Halt überfahren", 4: "LZB-Rechnerausfall",
    5: "LZB-Nachfahrauftrag", 6: "LZB-Funktionsprüfung",
}
ETCS_LEVEL = {0: "?", 1: "STM", 2: "L0", 3: "L1", 4: "L2", 5: "L3"}
ETCS_MODUS = ["?", "FS", "OS", "SR", "SH", "UN", "SL", "SB", "TR", "PT",
              "SF", "IS", "NP", "NL", "SE", "SN", "RV", "LS", "PS"]
ETCS_UEBERWACHT = {1, 2, 3, 4, 5, 16, 17}      # Modi mit Geschwindigkeitsüberwachung
ETCS_HALT = {8, 9}                              # Trip / Post Trip -> 0 km/h
VORSCHAU_HERKUNFT = {1: "Strecke", 3: "Hauptsignal", 9: "Rangiersignal", 14: "ETCS"}

SIGNAL_STILE = ("Ks", "H/V Licht", "Form (Flügel)", "Hl")

MS = 3.6   # m/s -> km/h
NODE_START = b"\x00\x00\x00\x00"
NODE_END = b"\xFF\xFF\xFF\xFF"


# ==========================================================================
# Zusi-3-Protokoll: Knoten/Attribut-Baum
# ==========================================================================
class Node:
    __slots__ = ("id", "children", "attrs")

    def __init__(self, nid):
        self.id = nid
        self.children = []
        self.attrs = []

    def child(self, nid):
        for c in self.children:
            if c.id == nid:
                return c
        return None

    def all_children(self, nid):
        return [c for c in self.children if c.id == nid]

    def attr(self, aid):
        for i, d in self.attrs:
            if i == aid:
                return d
        return None

    def single(self, aid):
        d = self.attr(aid)
        return struct.unpack("<f", d[:4])[0] if d and len(d) >= 4 else None

    def int(self, aid):
        d = self.attr(aid)
        return int.from_bytes(d, "little") if d else None

    def text(self, aid):
        d = self.attr(aid)
        return d.decode("cp1252", "replace") if d else None

    def path(self, *ids):
        n = self
        for i in ids:
            n = n.child(i) if n else None
        return n

    def dump(self, indent=0):
        pad = "  " * indent
        out = [f"{pad}Knoten 0x{self.id:04X}"]
        for aid, data in self.attrs:
            txt = data[:40].hex(" ")
            if len(data) == 4:
                txt += f"   (Single={struct.unpack('<f', data)[0]:.3f})"
            out.append(f"{pad}  Attr 0x{aid:04X}: {txt}")
        for c in self.children:
            out.extend(c.dump(indent + 1))
        return out


def enc_attr(aid, data: bytes) -> bytes:
    return struct.pack("<IH", len(data) + 2, aid) + data


def enc_node(nid, *content: bytes) -> bytes:
    return NODE_START + struct.pack("<H", nid) + b"".join(content) + NODE_END


class ZusiReader:
    def __init__(self, sock):
        self.sock = sock
        self.buf = bytearray()

    def _take(self, n):
        while len(self.buf) < n:
            chunk = self.sock.recv(65536)
            if not chunk:
                raise ConnectionError("Verbindung von Zusi geschlossen")
            self.buf.extend(chunk)
        out = bytes(self.buf[:n])
        del self.buf[:n]
        return out

    def read_node(self) -> Node:
        head = self._take(4)
        if head != NODE_START:
            raise ValueError(f"Unerwarteter Datenbeginn: {head.hex()}")
        return self._body()

    def _body(self) -> Node:
        node = Node(struct.unpack("<H", self._take(2))[0])
        while True:
            (length,) = struct.unpack("<I", self._take(4))
            if length == 0:
                node.children.append(self._body())
            elif length == 0xFFFFFFFF:
                return node
            else:
                aid = struct.unpack("<H", self._take(2))[0]
                node.attrs.append((aid, self._take(length - 2)))


# ==========================================================================
# Netzwerk-Thread
# ==========================================================================
class ZusiClient(threading.Thread):
    def __init__(self, host, port, out_queue):
        super().__init__(daemon=True)
        self.host, self.port = host, port
        self.q = out_queue
        self._stop_evt = threading.Event()
        self.sock = None
        self.mit_bedienung = True        # Führerstandsbedienung (PZB-Tasten) anfordern

    def stop(self):
        self._stop_evt.set()
        try:
            if self.sock:
                self.sock.shutdown(socket.SHUT_RDWR)
                self.sock.close()
        except OSError:
            pass

    def run(self):
        while not self._stop_evt.is_set():
            try:
                self._session()
            except Exception as e:  # noqa: BLE001
                if self._stop_evt.is_set():
                    break
                self.q.put(("status", f"Getrennt: {e} – neuer Versuch in 3 s", "red"))
                self.q.put(("reset",))
                self._stop_evt.wait(3)

    def _session(self):
        self.q.put(("status", f"Verbinde mit {self.host}:{self.port} …", "orange"))
        self.sock = socket.create_connection((self.host, self.port), timeout=5)
        self.sock.settimeout(None)
        self.sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        rd = ZusiReader(self.sock)

        # HELLO: Protokollversion 2, Client-Typ 2 = Fahrpult
        self.sock.sendall(enc_node(0x0001, enc_node(0x0001,
            enc_attr(0x0001, struct.pack("<H", 2)),
            enc_attr(0x0002, struct.pack("<H", 2)),
            enc_attr(0x0003, CLIENT_NAME.encode("cp1252")),
            enc_attr(0x0004, CLIENT_VERSION.encode("cp1252")))))
        a = rd.read_node().child(0x0002)
        if not a or (a.attr(0x0003) or b"\x01")[0] != 0:
            raise ConnectionError("Zusi hat HELLO abgelehnt")
        zusi_ver = a.text(0x0001) or "?"

        # NEEDED_DATA: Führerstandsanzeigen, Führerstandsbedienung (nur lesen:
        # PZB-Tasten) und Programmdaten (Buchfahrplan)
        teile = [enc_node(0x000A, *(enc_attr(0x0001, struct.pack("<H", i)) for i in FTD_IDS))]
        if self.mit_bedienung:
            teile.append(enc_node(0x000B))
        teile.append(enc_node(0x000C, *(enc_attr(0x0001, struct.pack("<H", i)) for i in PROG_IDS)))
        self.sock.sendall(enc_node(0x0002, enc_node(0x0003, *teile)))
        a = rd.read_node().child(0x0004)
        if not a or (a.attr(0x0001) or b"\x01")[0] != 0:
            if self.mit_bedienung:
                self.mit_bedienung = False
                raise ConnectionError("Zusi lehnt die Bedienungsdaten (PZB-Tasten) ab – "
                                      "nächster Versuch ohne")
            raise ConnectionError("Zusi hat Datenanforderung abgelehnt")
        self.q.put(("bed_angefordert", self.mit_bedienung))
        self.q.put(("status", f"Verbunden mit Zusi {zusi_ver}", "green"))
        self.q.put(("connected", time.monotonic()))

        while not self._stop_evt.is_set():
            top = rd.read_node()
            if top.id != 0x0002:
                continue
            ftd = top.child(0x000A)
            if ftd is not None:
                self.q.put(("ftd", ftd))
            prog = top.child(0x000C)
            if prog is not None:
                self.q.put(("prog", prog))
            bed = top.child(0x000B)
            if bed is not None:
                self.q.put(("bed", bed))


# ==========================================================================
# Buchfahrplan
# ==========================================================================
class Buchfahrplan:
    """Rohdaten-Buchfahrplan (XML) aus Zusi."""

    def __init__(self, raw: bytes):
        self.raw = raw
        root = self._parse(raw)
        self.tags = sorted({e.tag for e in root.iter()})
        bf = root if root.tag == "Buchfahrplan" else root.find(".//Buchfahrplan")
        if bf is None:
            raise ValueError("Kein <Buchfahrplan> im XML gefunden")
        self.zug = f"{bf.get('Gattung', '')} {bf.get('Nummer', '')}".strip()
        sp = bf.get("spMax")
        self.vmax_zug = float(sp) * MS if sp else None
        self.rows = []
        last_name = None
        for z in bf.iter("FplZeile"):
            try:
                L = float(z.get("FplLaufweg"))
            except (TypeError, ValueError):
                continue
            row = {"L": L, "gleis": z.get("FplRglGgl"), "vmax": None,
                   "km": None, "km_neu": None, "name": None, "ank": None, "abf": None}
            e = z.find("FplvMax")
            if e is not None and e.get("vMax"):
                row["vmax"] = float(e.get("vMax")) * MS
            e = z.find("Fplkm")
            if e is not None and e.get("km"):
                row["km"] = float(e.get("km"))
                if e.get("FplSprung") == "1" and e.get("FplkmNeu"):
                    row["km_neu"] = float(e.get("FplkmNeu"))
            e = z.find("FplName")
            if e is not None and e.get("FplNameText"):
                row["name"] = last_name = e.get("FplNameText")
            e = z.find("FplNameRechts")
            if e is not None and e.get("FplNameText"):
                row["name_r"] = e.get("FplNameText")
            e = z.find("FplAnk")
            if e is not None and e.get("Ank"):
                row["ank"] = e.get("Ank")
            e = z.find("FplAbf")
            if e is not None and e.get("Abf"):
                row["abf"] = e.get("Abf")
            if row["ank"] and not row["name"]:
                row["name"] = last_name
            self.rows.append(row)
        self.rows.sort(key=lambda r: r["L"])
        self.segments = self._km_segments()

    @staticmethod
    def _parse(raw: bytes):
        try:
            return ET.fromstring(raw)
        except ET.ParseError:
            txt = raw.decode("cp1252", "replace")
            if txt.startswith("<?xml"):
                txt = txt[txt.index("?>") + 2:]
            return ET.fromstring(txt)

    def _km_segments(self):
        """Abschnitte (L1,k1)->(L2,k2) zur Umrechnung Kilometer -> Laufweg."""
        pts = [r for r in self.rows if r["km"] is not None]
        segs = []
        for a, b in zip(pts, pts[1:]):
            k1 = a["km_neu"] if a["km_neu"] is not None else a["km"]
            k2 = b["km"]
            dL = b["L"] - a["L"]
            dk = abs(k2 - k1) * 1000
            if dL > 1 and abs(dk - dL) <= max(50.0, 0.1 * dL):
                segs.append((a["L"], k1, b["L"], k2))
        return segs

    def laufweg_aus_km(self, km):
        cands = []
        for L1, k1, L2, k2 in self.segments:
            lo, hi = min(k1, k2), max(k1, k2)
            if lo - 0.005 <= km <= hi + 0.005 and k1 != k2:
                f = min(1.0, max(0.0, (km - k1) / (k2 - k1)))
                cands.append(L1 + f * (L2 - L1))
        return cands

    @staticmethod
    def uhrzeit(ts):
        return ts.split(" ")[-1] if ts else ""

    def gilt_fuer(self, row, gegengleis):
        # FplRglGgl: 1 = eingleisige Strecke (gilt immer), 2 = Regelgleis, 3 = Gegengleis
        g = row["gleis"]
        if g not in ("2", "3"):
            return True
        return g == ("3" if gegengleis else "2")

    @property
    def hat_gegengleis(self):
        return any(r["gleis"] == "3" for r in self.rows)

    def vmax_konstant(self, L1, L2, gegengleis):
        """Buchfahrplan-Höchstgeschwindigkeit, wenn sie im ganzen Bereich L1..L2
        gleich bleibt, sonst None (Wechselpunkt in der Nähe)."""
        v = self.vmax_bei(L1, gegengleis)
        for row in self.rows:
            if L1 < row["L"] <= L2 and row["vmax"] is not None \
                    and self.gilt_fuer(row, gegengleis) and abs(row["vmax"] - (v or -1)) > 0.5:
                return None
        return v

    def vmax_bei(self, L, gegengleis=False):
        """Buchfahrplan-Höchstgeschwindigkeit (km/h) an Laufweg L."""
        v = None
        for row in self.rows:
            if row["L"] > L:
                break
            if row["vmax"] is not None and self.gilt_fuer(row, gegengleis):
                v = row["vmax"]
        return v


class GleisErkennung:
    """Erkennt Fahrten auf dem Gegengleis.
    Zusi meldet das Gleis nicht direkt. Die Streckenhöchstgeschwindigkeit (0x004D)
    gehört aber zum tatsächlich befahrenen Gleis. Wo der Buchfahrplan für Regel-
    und Gegengleis verschiedene Höchstgeschwindigkeiten nennt, zeigt der Vergleich,
    auf welchem Gleis der Zug fährt. Ein Wechsel gilt erst, wenn er über
    BESTAETIGUNG_M Meter Fahrweg bestätigt ist."""

    ABSTAND_M = 150        # Abstand zu Geschwindigkeitswechseln im Buchfahrplan
    BESTAETIGUNG_M = 200   # so weit muss ein neuer Befund stabil bleiben
    TOLERANZ_KMH = 1.0

    def __init__(self):
        self.gegengleis = False
        self.erkannt = False          # wurde schon einmal sicher erkannt?
        self.grund = "noch keine Erkennung – Regelgleis angenommen"
        self._kandidat = None
        self._kand_seit = None
        self._letzter_weg = None

    def update(self, fpl, pos, v_strecke_kmh, gesamtweg, km, zuglaenge):
        if fpl is None or pos is None or gesamtweg is None:
            return
        if self._letzter_weg is not None and gesamtweg < self._letzter_weg - 5:
            self._kandidat = None           # Sprung zurück (neue Fahrt)
        self._letzter_weg = gesamtweg
        if not fpl.hat_gegengleis:
            self.gegengleis, self.erkannt = False, True
            self.grund = "Buchfahrplan ohne Gegengleis-Angaben – Regelgleis"
            return
        if not v_strecke_kmh:
            return
        L1, L2 = pos - zuglaenge - self.ABSTAND_M, pos + self.ABSTAND_M
        vr = fpl.vmax_konstant(L1, L2, False)
        vg = fpl.vmax_konstant(L1, L2, True)
        if vr is None or vg is None or abs(vr - vg) < self.TOLERANZ_KMH:
            return                          # hier nicht unterscheidbar
        passt_r = abs(v_strecke_kmh - vr) < self.TOLERANZ_KMH
        passt_g = abs(v_strecke_kmh - vg) < self.TOLERANZ_KMH
        if passt_r == passt_g:
            return                          # z. B. Langsamfahrstelle
        befund = passt_g
        if befund == self.gegengleis and self.erkannt:
            self._kandidat = None
            return
        if self._kandidat != befund:
            self._kandidat, self._kand_seit = befund, gesamtweg
        if gesamtweg - self._kand_seit >= self.BESTAETIGUNG_M or not self.erkannt:
            self.gegengleis, self.erkannt, self._kandidat = befund, True, None
            gl = "Gegengleis" if befund else "Regelgleis"
            ort = f" seit km {km:.1f}" if km is not None else ""
            self.grund = (f"{gl}{ort} (Strecke {v_strecke_kmh:.0f} km/h, Fahrplan "
                          f"Regelgleis {vr:.0f} / Gegengleis {vg:.0f} km/h)")


class Laufweg:
    """Position im Buchfahrplan = Gesamtweg - Offset, kalibriert über Kilometrierung."""

    def __init__(self):
        self.offset = 0.0
        self.kalibriert = False
        self._last = 0.0

    def jetzt(self, gesamtweg):
        return None if gesamtweg is None else gesamtweg - self.offset

    def kalibrieren(self, fpl, km, gesamtweg):
        if fpl is None or km is None or gesamtweg is None:
            return
        t = time.monotonic()
        if t - self._last < 2.0:
            return
        self._last = t
        cands = fpl.laufweg_aus_km(km)
        if not cands:
            return
        est = gesamtweg - self.offset
        best = min(cands, key=lambda c: abs(c - est))
        diff = best - est
        if not self.kalibriert:
            if len(cands) == 1 or abs(diff) < 3000:
                self.offset = gesamtweg - best
                self.kalibriert = True
        elif 30 < abs(diff) < 3000:
            self.offset = gesamtweg - best



# ==========================================================================
# La (Zusammenstellung der vorübergehenden Langsamfahrstellen)
# Zusi zeigt echte Langsamfahrstellen erst an, wenn man drin ist. Darum liest
# Zusi Tacho das La-Heft (PDF) ein, speichert die Einträge in zusi_la.csv und
# kündigt sie 2 km vorher an.
# ==========================================================================
LA_DATEI = _os.path.join(_os.path.dirname(KONFIG_DATEI), "zusi_la.csv")


class PdfText:
    """Sehr kleiner PDF-Textleser (nur Standardbibliothek).
    Liefert je Seite Textstücke mit Position: (x0, x1, y, schriftgröße, text).
    Ausgelegt auf PDFs aus LibreOffice/Word (Flate, TrueType/Type0 mit ToUnicode)."""

    def __init__(self, data: bytes):
        self.d = data
        self.objs = {}
        for m in re.finditer(rb"(\d+)\s+(\d+)\s+obj\b(.*?)\bendobj", data, re.S):
            self.objs[int(m.group(1))] = m.group(3)
        self._objstreams()
        self._fontcache = {}

    # ---- Grundlagen ---------------------------------------------------
    def _objstreams(self):
        for num, body in list(self.objs.items()):
            if b"/ObjStm" not in body:
                continue
            try:
                raw = self.stream(body)
                n = int(re.search(rb"/N\s+(\d+)", body).group(1))
                first = int(re.search(rb"/First\s+(\d+)", body).group(1))
                kopf = raw[:first].split()
                for i in range(n):
                    onum, off = int(kopf[2 * i]), int(kopf[2 * i + 1])
                    ende = int(kopf[2 * i + 3]) if i + 1 < n else len(raw) - first
                    self.objs.setdefault(onum, raw[first + off:first + ende])
            except Exception:  # noqa: BLE001
                pass

    def obj(self, ref):
        if isinstance(ref, int):
            return self.objs.get(ref, b"")
        m = re.match(rb"\s*(\d+)\s+\d+\s+R", ref)
        return self.objs.get(int(m.group(1)), b"") if m else ref

    def stream(self, body):
        m = re.search(rb"stream\r?\n", body)
        if not m:
            return b""
        raw = body[m.end():]
        e = raw.rfind(b"endstream")
        if e >= 0:
            raw = raw[:e]
        raw = raw.rstrip(b"\r\n")
        dic = body[:m.start()]
        if b"FlateDecode" in dic:
            try:
                return zlib.decompress(raw)
            except zlib.error:
                return zlib.decompressobj().decompress(raw)
        return raw

    @staticmethod
    def _dict_eintrag(dic, key):
        """Wert eines Dictionary-Eintrags: Referenz, <<...>> oder [...]."""
        m = re.search(rb"/" + key + rb"(?![A-Za-z])\s*", dic)
        if not m:
            return None
        rest = dic[m.end():]
        r = re.match(rb"(\d+\s+\d+\s+R)", rest)
        if r:
            return r.group(1)
        if rest.startswith(b"<<"):
            tiefe, i = 0, 0
            while i < len(rest):
                if rest[i:i + 2] == b"<<":
                    tiefe += 1; i += 2; continue
                if rest[i:i + 2] == b">>":
                    tiefe -= 1; i += 2
                    if tiefe == 0:
                        return rest[:i]
                    continue
                i += 1
        if rest.startswith(b"["):
            return rest[:rest.index(b"]") + 1]
        r = re.match(rb"([^\s/<>\[\]]+)", rest)
        return r.group(1) if r else None

    def _aufloesen(self, wert):
        while wert is not None and re.fullmatch(rb"\s*\d+\s+\d+\s+R\s*", wert):
            wert = self.obj(wert)
        return wert

    # ---- Seiten ---------------------------------------------------------
    def seiten(self):
        wurzel = None
        for body in self.objs.values():
            if re.search(rb"/Type\s*/Catalog", body):
                wurzel = self._aufloesen(self._dict_eintrag(body, b"Pages"))
                break
        out = []

        def lauf(knoten, res_erbe):
            res = self._dict_eintrag(knoten, b"Resources") or res_erbe
            if re.search(rb"/Type\s*/Pages", knoten):
                kids = self._dict_eintrag(knoten, b"Kids") or b"[]"
                for r in re.findall(rb"\d+\s+\d+\s+R", kids):
                    lauf(self.obj(r), res)
            else:
                out.append((knoten, res))
        if wurzel:
            lauf(wurzel, None)
        else:   # Notlösung: alle Page-Objekte in Dateireihenfolge
            for body in self.objs.values():
                if re.search(rb"/Type\s*/Page(?!s)", body):
                    out.append((body, self._dict_eintrag(body, b"Resources")))
        return out

    def _fonts(self, res):
        res = self._aufloesen(res) or b""
        fd = self._aufloesen(self._dict_eintrag(res, b"Font")) or b""
        fonts = {}
        for name, ref in re.findall(rb"/([^\s/<>\[\]]+)\s+(\d+\s+\d+\s+R)", fd):
            key = ref
            if key not in self._fontcache:
                self._fontcache[key] = self._font_laden(self.obj(ref))
            fonts[name] = self._fontcache[key]
        return fonts

    def _font_laden(self, body):
        f = {"map": {}, "zwei": b"Type0" in body, "w": {}, "first": 0, "dw": 1000}
        tu = self._dict_eintrag(body, b"ToUnicode")
        if tu:
            cmap = self.stream(self.obj(tu))
            for blk in re.findall(rb"beginbfchar(.*?)endbfchar", cmap, re.S):
                for a, b in re.findall(rb"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>", blk):
                    f["map"][int(a, 16)] = bytes.fromhex(b.decode()).decode("utf-16-be", "replace")
            for blk in re.findall(rb"beginbfrange(.*?)endbfrange", cmap, re.S):
                for a, b, c in re.findall(rb"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>\s*(<[0-9A-Fa-f]+>|\[[^\]]*\])", blk):
                    lo, hi = int(a, 16), int(b, 16)
                    if c.startswith(b"["):
                        for i, h in enumerate(re.findall(rb"<([0-9A-Fa-f]+)>", c)):
                            f["map"][lo + i] = bytes.fromhex(h.decode()).decode("utf-16-be", "replace")
                    else:
                        start = int(c[1:-1], 16)
                        for i in range(hi - lo + 1):
                            f["map"][lo + i] = chr(start + i)
        if not f["zwei"]:
            fc = self._dict_eintrag(body, b"FirstChar")
            f["first"] = int(fc) if fc and fc.isdigit() else 0
            w = self._aufloesen(self._dict_eintrag(body, b"Widths"))
            if w:
                f["w"] = {f["first"] + i: float(x) for i, x in enumerate(re.findall(rb"-?[\d.]+", w))}
        else:
            df = self._aufloesen(self._dict_eintrag(body, b"DescendantFonts")) or b""
            r = re.search(rb"\d+\s+\d+\s+R", df)
            if r:
                cid = self.obj(r.group(0))
                dw = self._dict_eintrag(cid, b"DW")
                f["dw"] = float(dw) if dw else 1000.0
                w = self._aufloesen(self._dict_eintrag(cid, b"W")) or b""
                toks = re.findall(rb"\[|\]|-?[\d.]+", w[1:-1] if w.startswith(b"[") else w)
                i = 0
                while i < len(toks):
                    c1 = int(float(toks[i]))
                    if i + 1 < len(toks) and toks[i + 1] == b"[":
                        j = i + 2
                        k = 0
                        while toks[j] != b"]":
                            f["w"][c1 + k] = float(toks[j]); j += 1; k += 1
                        i = j + 1
                    elif i + 2 < len(toks):
                        c2, wv = int(float(toks[i + 1])), float(toks[i + 2])
                        for c in range(c1, c2 + 1):
                            f["w"][c] = wv
                        i += 3
                    else:
                        break
        return f

    # ---- Inhalt -----------------------------------------------------------
    _TOK = re.compile(rb"\s*(?:(\((?:\\.|[^\\)])*\))|(<[0-9A-Fa-f\s]*>)|(\[)|(\])|(/[^\s/<>\[\]()]+)|"
                      rb"(-?\d*\.?\d+)|([A-Za-z'\"*]+)|(<<|>>)|(%[^\n]*))", re.S)

    @staticmethod
    def _lit(s):
        s = s[1:-1]
        out, i = bytearray(), 0
        esc = {b"n": 10, b"r": 13, b"t": 9, b"b": 8, b"f": 12}
        while i < len(s):
            c = s[i:i + 1]
            if c == b"\\":
                n = s[i + 1:i + 2]
                if n in esc:
                    out.append(esc[n]); i += 2
                elif n.isdigit():
                    m = re.match(rb"[0-7]{1,3}", s[i + 1:])
                    out.append(int(m.group(0), 8) & 255); i += 1 + len(m.group(0))
                elif n in (b"\n", b"\r"):
                    i += 2
                else:
                    out += n; i += 2
            else:
                out += c; i += 1
        return bytes(out)

    def seiten_text(self):
        """-> Liste je Seite: [(x0, x1, y, size, text), ...] (y von oben nach unten wachsend)."""
        alle = []
        for knoten, res in self.seiten():
            fonts = self._fonts(res)
            mb = self._dict_eintrag(knoten, b"MediaBox")
            hoehe = 842.0
            if mb:
                z = re.findall(rb"-?[\d.]+", self._aufloesen(mb) or b"")
                if len(z) == 4:
                    hoehe = float(z[3])
            cont = self._dict_eintrag(knoten, b"Contents")
            daten = b""
            if cont:
                cont = self._aufloesen(cont) if not cont.startswith(b"[") else cont
                if cont.startswith(b"["):
                    for r in re.findall(rb"\d+\s+\d+\s+R", cont):
                        daten += self.stream(self.obj(r)) + b"\n"
                else:
                    daten = self.stream(cont)
            alle.append(self._interpretieren(daten, fonts, hoehe))
        return alle

    def _interpretieren(self, daten, fonts, hoehe):
        out = []
        ctm = [1, 0, 0, 1, 0, 0]
        stapel = []
        tm = lm = [1, 0, 0, 1, 0, 0]
        font, fs, tc, tw, th, tl, rise = None, 1.0, 0.0, 0.0, 1.0, 0.0, 0.0
        ops = []

        def mul(a, b):
            return [a[0] * b[0] + a[1] * b[2], a[0] * b[1] + a[1] * b[3],
                    a[2] * b[0] + a[3] * b[2], a[2] * b[1] + a[3] * b[3],
                    a[4] * b[0] + a[5] * b[2] + b[4], a[4] * b[1] + a[5] * b[3] + b[5]]

        def zeigen(roh):
            nonlocal tm
            if font is None:
                return
            if font["zwei"]:
                codes = [int.from_bytes(roh[i:i + 2], "big") for i in range(0, len(roh) - 1, 2)]
            else:
                codes = list(roh)
            txt = []
            m = mul([fs * th, 0, 0, fs, 0, rise], mul(tm, ctm))
            x0 = m[4]
            y = m[5]
            breite = 0.0
            for c in codes:
                ch = font["map"].get(c, chr(c) if not font["zwei"] else "")
                txt.append(ch)
                w = font["w"].get(c, font["dw"] if font["zwei"] else 500.0) / 1000.0
                dx = (w * fs + tc + (tw if ch == " " else 0.0)) * th
                breite += dx
            tm = mul([1, 0, 0, 1, breite, 0], tm)
            m2 = mul([fs * th, 0, 0, fs, 0, rise], mul(tm, ctm))
            groesse = abs(fs * mul(tm, ctm)[3]) or fs
            out.append((x0, m2[4], hoehe - y, groesse, "".join(txt)))

        for m in self._TOK.finditer(daten):
            lit, hx, auf, zu, name, zahl, op, dic, kom = m.groups()
            if kom or dic:
                continue
            if lit is not None:
                ops.append(("s", self._lit(lit)))
            elif hx is not None:
                h = re.sub(rb"\s", b"", hx[1:-1])
                if len(h) % 2:
                    h += b"0"
                ops.append(("s", bytes.fromhex(h.decode())))
            elif auf:
                ops.append(("[", None))
            elif zu:
                arr = []
                while ops and ops[-1][0] != "[":
                    arr.insert(0, ops.pop())
                if ops:
                    ops.pop()
                ops.append(("a", arr))
            elif name is not None:
                ops.append(("n", name[1:]))
            elif zahl is not None:
                ops.append(("z", float(zahl)))
            elif op is not None:
                a = [v for _, v in ops]
                ops = []
                o = op
                try:
                    if o == b"q":
                        stapel.append(ctm[:])
                    elif o == b"Q":
                        ctm = stapel.pop() if stapel else ctm
                    elif o == b"cm" and len(a) >= 6:
                        ctm = mul([float(x) for x in a[-6:]], ctm)
                    elif o == b"BT":
                        tm = lm = [1, 0, 0, 1, 0, 0]
                    elif o == b"Tf" and len(a) >= 2:
                        font = fonts.get(a[-2]) or {"map": {}, "zwei": False, "w": {}, "dw": 500}
                        fs = float(a[-1])
                    elif o == b"Tc":
                        tc = float(a[-1])
                    elif o == b"Tw":
                        tw = float(a[-1])
                    elif o == b"Tz":
                        th = float(a[-1]) / 100.0
                    elif o == b"TL":
                        tl = float(a[-1])
                    elif o == b"Ts":
                        rise = float(a[-1])
                    elif o == b"Td":
                        lm = mul([1, 0, 0, 1, float(a[-2]), float(a[-1])], lm); tm = lm
                    elif o == b"TD":
                        tl = -float(a[-1])
                        lm = mul([1, 0, 0, 1, float(a[-2]), float(a[-1])], lm); tm = lm
                    elif o == b"Tm" and len(a) >= 6:
                        lm = tm = [float(x) for x in a[-6:]]
                    elif o == b"T*":
                        lm = mul([1, 0, 0, 1, 0, -tl], lm); tm = lm
                    elif o == b"Tj":
                        zeigen(a[-1])
                    elif o == b"'":
                        lm = mul([1, 0, 0, 1, 0, -tl], lm); tm = lm; zeigen(a[-1])
                    elif o == b'"':
                        tw, tc = float(a[-3]), float(a[-2])
                        lm = mul([1, 0, 0, 1, 0, -tl], lm); tm = lm; zeigen(a[-1])
                    elif o == b"TJ":
                        for typ, v in a[-1]:
                            if typ == "s":
                                zeigen(v)
                            elif typ == "z":
                                tm = mul([1, 0, 0, 1, -v / 1000.0 * fs * th, 0], tm)
                except (IndexError, ValueError, TypeError):
                    pass
        return out

    @staticmethod
    def zeilen(stuecke, toleranz=1.5):
        """Textstücke zu Zeilen und Wörtern zusammenfassen.
        -> [(y, [(x0, x1, text), ...]), ...] von oben nach unten."""
        stuecke = sorted(stuecke, key=lambda s: (round(s[2], 1), s[0]))
        zeilen = []
        for x0, x1, y, size, t in stuecke:
            if not t.strip() and not zeilen:
                continue
            for z in zeilen:
                if abs(z[0] - y) <= toleranz:
                    z[1].append((x0, x1, size, t))
                    break
            else:
                zeilen.append([y, [(x0, x1, size, t)]])
        out = []
        for y, teile in sorted(zeilen, key=lambda z: z[0]):
            teile.sort(key=lambda s: s[0])
            woerter = []
            for x0, x1, size, t in teile:
                if woerter and x0 - woerter[-1][1] < max(size * 0.25, 1.0):
                    a = woerter[-1]
                    woerter[-1] = (a[0], x1, a[2] + t)
                else:
                    woerter.append((x0, x1, t))
            woerter = [(a, b, t.strip()) for a, b, t in woerter if t.strip()]
            if woerter:
                out.append((y, woerter))
        return out


# Referenz-Layout des Zusi-La-Hefts: Mitte der Spaltennummern 1..8 und Spaltengrenzen
LA_REF_MITTEN = [39, 85, 150, 203, 250, 286, 315, 360]
LA_REF_GRENZEN = [50, 120, 183, 229, 272, 300, 330]
LA_KOPFWOERTER = {"Lfd.", "In Betriebsstelle", "Ortsangabe", "Geschwin-", "Uhrzeit", "In", "Außer",
                  "Gründe und", "Nr.", "oder", "digkeit", "Kraft", "sonstige", "zwischen den",
                  "Besonder-", "betroffene", "ab", "Angaben", "Betriebsstellen", "heiten", "Züge"}
LA_FELDER = ["Schluessel", "Nr", "Strecke", "Streckenname", "Betriebsstellen", "km_von", "km_bis",
             "Laenge_m", "v_kmh", "Besonderheit", "Gleis", "Bedingung", "In_Kraft", "Ausser_Kraft",
             "Gruende", "Neu", "Aktiv", "Quelle"]


def _spaltengrenzen(mitten):
    g = []
    for i, ref in enumerate(LA_REF_GRENZEN):
        r0, r1 = LA_REF_MITTEN[i], LA_REF_MITTEN[i + 1]
        m0, m1 = mitten[i], mitten[i + 1]
        g.append(m0 + (ref - r0) * (m1 - m0) / (r1 - r0))
    return g


def _zellen_text(zeilen):
    """Zeilen einer Zelle zusammenfügen: Trennstriche am Zeilenende auflösen."""
    out = ""
    for t in zeilen:
        t = t.strip()
        if not t:
            continue
        if not out:
            out = t
        elif t == "-":
            out += " -"
        elif out.endswith(" -"):
            out += " " + t
        elif out.endswith("-") and t[:1].islower():
            out = out[:-1] + t
        else:
            out += " " + t
    return out


def _datum(t):
    return re.sub(r"(\d\d\.\d\d\.)\s+(\d\d)\b", r"\1\2", t).strip()


def _km(t):
    try:
        return float(t.replace(",", "."))
    except ValueError:
        return None


def la_gleis(bedingung):
    b = (bedingung or "").lower()
    if "gegenri" in b or "gegengl" in b:
        return "Gegengleis"
    if "regelgl" in b or "dchg hgl" in b:
        return "Regelgleis"
    return "alle"


def la_schluessel(e):
    """Eindeutiger Schlüssel eines Eintrags – zum Abgleich beim Import."""
    v = e.get("v_kmh") or (e.get("Besonderheit") or "")[:20]
    return f"{e.get('Strecke', '')}|{e.get('km_von', '')}|{e.get('km_bis', '')}|{v}|{e.get('Gleis', '')}"


def la_aus_pdf(pdf_text_cls, daten: bytes):
    """-> (eintraege, ausgabe_text). eintraege = Liste von dicts mit LA_FELDER."""
    pdf = pdf_text_cls(daten)
    seiten = pdf.seiten_text()
    ausgabe = ""
    eintraege = []
    strecke, streckenname = "", ""
    for si, stuecke in enumerate(seiten):
        zeilen = pdf.zeilen(stuecke)
        if si == 0:
            txt = " ".join(t for _, w in zeilen for _, _, t in w)
            m = re.search(r"(\d+\.\s*Ausgabe\s*\d{4})", txt)
            g = re.search(r"Gültig ab\s*([^,]+?\d{4})", txt)
            ausgabe = " ".join(x for x in (m and m.group(1), g and "gültig ab " + g.group(1)) if x)
        kopf_y, mitten = None, None
        for y, w in zeilen:
            if len(w) == 8 and [t for _, _, t in w] == list("12345678"):
                kopf_y, mitten = y, [(a + b) / 2 for a, b, _ in w]
                break
        if mitten is None:
            continue
        grenzen = _spaltengrenzen(mitten)
        # Zeilen nach dem Kopf, ohne Spaltenüberschriften
        daten_z = [(y, w) for y, w in zeilen if y > kopf_y + 1
                   and not all(t in LA_KOPFWOERTER for _, _, t in w)]
        # in Blöcke zerlegen (größerer Zeilenabstand = neuer Eintrag)
        bloecke, akt, letzt_y = [], [], None
        for y, w in daten_z:
            ist_kopf = (w[0][1] < grenzen[0] + 10 and re.fullmatch(r"\d+[a-z]?", w[0][2])
                        and len(w) >= 2 and w[1][0] > grenzen[0] + 5 and w[1][0] < grenzen[1]
                        and w[0][2] not in ("+",) and w[1][1] > grenzen[2])
            if ist_kopf or (letzt_y is not None and y - letzt_y > 11.5):
                if akt:
                    bloecke.append(akt)
                akt = []
            akt.append((y, w, bool(ist_kopf)))
            letzt_y = y
        if akt:
            bloecke.append(akt)
        for blk in bloecke:
            if blk[0][2]:     # Streckenkopf (evtl. über 2 Zeilen)
                w = blk[0][1]
                strecke = w[0][2]
                streckenname = _zellen_text([" ".join(t for _, _, t in w[1:])] +
                                            [" ".join(t for _, _, t in ww) for _, ww, _ in blk[1:]])
                continue
            spalten = [[] for _ in range(8)]
            for y, w, _ in blk:
                proz = [[] for _ in range(8)]
                for x0, x1, t in w:
                    i = sum(1 for g in grenzen if x0 >= g - 2)
                    proz[i].append(t)
                for i in range(8):
                    if proz[i]:
                        spalten[i].append(" ".join(proz[i]))
            nr_txt = " ".join(spalten[0])
            nr = re.search(r"\d+", nr_txt)
            if not nr and not spalten[2]:
                continue
            e = {k: "" for k in LA_FELDER}
            e["Nr"] = nr.group(0) if nr else ""
            e["Neu"] = "1" if "+" in nr_txt else ""
            e["Strecke"], e["Streckenname"] = strecke, streckenname
            e["Betriebsstellen"] = _zellen_text(spalten[1])
            ort = " ".join(spalten[2])
            m = re.search(r"(\d+,\d+)\s*[–\-]\s*(\d+,\d+)", ort)
            if m:
                e["km_von"], e["km_bis"] = m.group(1), m.group(2)
            else:
                m = re.search(r"(\d+,\d+)", ort)
                if m:
                    e["km_von"] = e["km_bis"] = m.group(1)
            m = re.search(r"(\d+)\s*m\b", ort)
            if m:
                e["Laenge_m"] = m.group(1)
            rest_ort = re.sub(r"(\d+,\d+)\s*[–\-]\s*(\d+,\d+)|\d+,\d+|\d+\s*m\b", "", ort).strip()
            sp4 = _zellen_text(spalten[3])
            if re.fullmatch(r"\d{1,3}", sp4):
                e["v_kmh"] = sp4
            else:
                e["Besonderheit"] = sp4
            if rest_ort:
                e["Besonderheit"] = (e["Besonderheit"] + " (" + rest_ort + ")").strip()
            e["Bedingung"] = _zellen_text(spalten[4])
            e["Gleis"] = la_gleis(e["Bedingung"])
            e["In_Kraft"] = _datum(" ".join(spalten[5]))
            e["Ausser_Kraft"] = _datum(" ".join(spalten[6]))
            e["Gruende"] = _zellen_text(spalten[7])
            e["Aktiv"] = "1"
            e["Quelle"] = "La-PDF " + ausgabe if ausgabe else "La-PDF"
            e["Schluessel"] = la_schluessel(e)
            eintraege.append(e)
    return eintraege, ausgabe


_LA_ALLGEMEIN = {"hp", "bft", "pbf", "gbf", "hbf", "bf", "üst", "ust", "abzw", "awanst", "bk", "sbk",
                 "ferngl", "pz", "gl", "asig", "esig", "b"}


def _la_tokens(name):
    n = (name or "").lower()
    for ch in "=-()/.,":
        n = n.replace(ch, " ")
    return [t for t in n.split() if t and t not in _LA_ALLGEMEIN]


def _la_abk(a, b):
    """a ist Abkürzung von b (oder gleich): gleicher Anfang, Buchstaben in Reihenfolge."""
    if len(a) > len(b):
        a, b = b, a
    if a == b:
        return True
    if a[0] != b[0]:
        return False
    it = iter(b)
    return all(c in it for c in a)


def la_name_passt(x, y):
    tx, ty = _la_tokens(x), _la_tokens(y)
    if not tx or not ty:
        return False
    n = min(len(tx), len(ty))
    return all(_la_abk(tx[i], ty[i]) for i in range(n))


class LaDatei:
    """La-Einträge in zusi_la.csv (mit Excel bearbeitbar, Trennzeichen ;)."""

    def __init__(self, pfad=LA_DATEI):
        self.pfad = pfad
        self.eintraege = []
        self.fehler = None
        self.laden()

    def laden(self):
        self.eintraege, self.fehler = [], None
        if not _os.path.exists(self.pfad):
            return
        try:
            with open(self.pfad, encoding="utf-8-sig", newline="") as f:
                for row in csv.DictReader(f, delimiter=";"):
                    e = {k: (row.get(k) or "").strip() for k in LA_FELDER}
                    if not e["Schluessel"]:
                        e["Schluessel"] = la_schluessel(e)
                    self.eintraege.append(e)
        except (OSError, csv.Error, UnicodeDecodeError) as ex:
            self.fehler = f"{self.pfad}: {ex}"

    def speichern(self):
        with open(self.pfad, "w", encoding="utf-8-sig", newline="") as f:
            w = csv.DictWriter(f, fieldnames=LA_FELDER, delimiter=";", extrasaction="ignore")
            w.writeheader()
            for e in self.eintraege:
                w.writerow(e)

    def importieren(self, pdf_daten: bytes):
        """Neue La-PDF einlesen: fehlende Einträge hinzufügen, leere Felder ergänzen.
        Vorhandene Werte (auch eigene Änderungen) bleiben unverändert."""
        neu_liste, ausgabe = la_aus_pdf(PdfText, pdf_daten)
        if not neu_liste:
            raise ValueError("In der PDF wurden keine La-Einträge gefunden.")
        index = {e["Schluessel"]: e for e in self.eintraege}
        bericht = {"ausgabe": ausgabe, "gelesen": len(neu_liste), "neu": [], "ergaenzt": [],
                   "gleich": 0, "nicht_mehr": []}
        gesehen = set()
        for e in neu_liste:
            gesehen.add(e["Schluessel"])
            alt = index.get(e["Schluessel"])
            if alt is None:
                self.eintraege.append(e)
                index[e["Schluessel"]] = e
                bericht["neu"].append(e)
                continue
            felder = [k for k in LA_FELDER if k not in ("Aktiv", "Quelle") and not alt.get(k) and e.get(k)]
            for k in felder:
                alt[k] = e[k]
            if felder:
                bericht["ergaenzt"].append((alt, felder))
            else:
                bericht["gleich"] += 1
        bericht["nicht_mehr"] = [e for e in self.eintraege if e["Schluessel"] not in gesehen]
        self.speichern()
        return bericht


def la_zuordnen(fpl, eintraege, max_abstand_m=20000.0):
    """La-Einträge auf den Laufweg des Buchfahrplans legen.
    Ein Eintrag gilt, wenn eine seiner Betriebsstellen im Buchfahrplan steht,
    sein km-Bereich in der Nähe liegt und die km-Richtung zur Fahrtrichtung passt."""
    if fpl is None:
        return []
    fpl_namen = [(r["L"], n) for r in fpl.rows for n in (r.get("name"), r.get("name_r")) if n]
    out = []
    for e in eintraege:
        if e.get("Aktiv", "1") in ("0", "nein", "Nein"):
            continue
        kv, kb = _km(e.get("km_von", "")), _km(e.get("km_bis", ""))
        if kv is None or kb is None:
            continue
        namen = [n.strip() for n in (e.get("Betriebsstellen") or "").split(" - ") if n.strip()]
        orte = [L for L, fn in fpl_namen if any(la_name_passt(n, fn) for n in namen)]
        if not orte:
            strecke_namen = [n.strip() for n in re.split(r" - ", e.get("Streckenname") or "") if n.strip()]
            orte = [L for L, fn in fpl_namen if any(la_name_passt(n, fn) for n in strecke_namen)]
        if not orte:
            continue
        cv, cb = fpl.laufweg_aus_km(kv), fpl.laufweg_aus_km(kb)
        if not cv or not cb:
            continue
        laenge = abs(kb - kv) * 1000.0
        best = None
        for a in cv:
            for b in cb:
                if laenge > 0:
                    if b <= a or abs((b - a) - laenge) > max(100.0, 0.3 * laenge):
                        continue
                elif abs(b - a) > 1:
                    continue
                abst = min(abs((a + b) / 2 - L) for L in orte)
                if abst <= max_abstand_m and (best is None or abst < best[0]):
                    best = (abst, a, b)
        if best is None:
            continue
        v = e.get("v_kmh")
        try:
            v = float(v) if v else None
        except ValueError:
            v = None
        km_t = e["km_von"] if kv == kb else f"{e['km_von']}–{e['km_bis']}"
        text = e.get("Besonderheit") or ""
        if not v:
            text = " – ".join(t for t in (text, e.get("Gruende")) if t)
        item = {"nr": e.get("Nr", ""), "von": best[1], "bis": best[2], "v": v,
                "gleis": e.get("Gleis") or "alle", "km": km_t, "text": text,
                "grund": e.get("Gruende", ""), "strecke": e.get("Strecke", "")}
        if not v and any(not o["v"] and o["text"] == text and abs(o["von"] - item["von"]) < 50 for o in out):
            continue
        out.append(item)
    out.sort(key=lambda o: o["von"])
    return out


# ==========================================================================
# Einstellungen
# ==========================================================================
class Konfig(dict):
    STANDARD = {"host": DEFAULT_HOST, "port": DEFAULT_PORT, "stil": "Ks",
                "gegengleis": False, "gleis": "Automatisch", "la_beachten": True,
                "signal_speed": "Automatisch", "signal_dist": "Automatisch",
                "pzb_system": "Automatisch", "pzb_schaetzen": "Automatisch",
                "la_datei": True, "pzb_startprog": True}

    def __init__(self):
        super().__init__(self.STANDARD)
        try:
            with open(KONFIG_DATEI, encoding="utf-8") as f:
                daten = _json.load(f)
            self.update(daten)
            if "gleis" not in daten and daten.get("gegengleis"):
                self["gleis"] = "Gegengleis"      # alte Einstellung übernehmen
        except (OSError, ValueError):
            pass

    def speichern(self):
        try:
            with open(KONFIG_DATEI, "w", encoding="utf-8") as f:
                _json.dump(dict(self), f, indent=2, ensure_ascii=False)
        except OSError:
            pass


# ==========================================================================
# Automatische Erkennung des Aufbaus von "Status Signale" (0x00B4)
# ==========================================================================
def _flatten(node, prefix=()):
    """-> Liste (pfad_string, bytes). Wiederholte Unterknoten bekommen #n."""
    out = []
    zaehler = {}
    for aid, data in node.attrs:
        out.append(("/".join(prefix + (f"{aid:04X}",)), data))
    for c in node.children:
        n = zaehler.get(c.id, 0) + 1
        zaehler[c.id] = n
        name = f"{c.id:04X}" + (f"#{n}" if n > 1 else "")
        out.extend(_flatten(c, prefix + (name,)))
    return out


def _parent(pfad):
    return pfad.rsplit("/", 1)[0] if "/" in pfad else ""


class SignalErkennung:
    """
    Sucht im Knoten "Status Signale" selbstständig
      * die Entfernung: der Wert, der beim Fahren genau um den gefahrenen Weg abnimmt
      * die Geschwindigkeit: ein Wert daneben mit typischen Signalwerten
        (-1 = frei, 0 = Halt, Vielfache von 5 km/h)
    Pfade können in der Diagnose auch fest eingestellt werden.
    """

    def __init__(self, konfig):
        self.konfig = konfig
        self.reset()

    def reset(self):
        self.raw = {}          # pfad -> bytes (gemerged, auch bei "nur Änderungen senden")
        self.werte = {}        # pfad -> float (nur 4-Byte-Attribute)
        self.prev = {}
        self.prev_weg = None
        self.score_d = {}
        self.score_v = {}
        self.gesehen = {}      # pfad -> Menge gesehener (gerundeter) Werte
        self.empfangen = 0

    def update(self, node, gesamtweg):
        self.empfangen += 1
        for pfad, data in _flatten(node):
            self.raw[pfad] = data
            if len(data) == 4:
                v = struct.unpack("<f", data)[0]
                if v == v and abs(v) < 1e7:          # NaN / Unsinn ausschließen
                    self.werte[pfad] = v
                    self.gesehen.setdefault(pfad, set()).add(round(v, 1))
                    if len(self.gesehen[pfad]) > 50:
                        self.gesehen[pfad] = set(list(self.gesehen[pfad])[-50:])
        # Geschwindigkeits-Plausibilität
        for pfad, v in self.werte.items():
            kmh = v * MS
            typisch = (abs(v + 1) < 0.01 or abs(v) < 0.01 or
                       (0 < kmh <= 300 and abs(kmh / 5 - round(kmh / 5)) < 0.03))
            s = self.score_v.get(pfad, 0) + (1 if typisch else -3)
            self.score_v[pfad] = max(-10, min(20, s))
        # Entfernung: Abnahme = gefahrener Weg
        if gesamtweg is None:
            return
        if self.prev_weg is None:
            self.prev, self.prev_weg = dict(self.werte), gesamtweg
            return
        dw = gesamtweg - self.prev_weg
        if abs(dw) < 3:
            return
        for pfad, v in self.werte.items():
            if pfad not in self.prev:
                continue
            dv = v - self.prev[pfad]
            if abs(dv + dw) <= max(2.0, 0.05 * abs(dw)):
                d = 1
            elif dv > 50:            # Signal passiert -> Sprung auf nächstes Signal
                d = 0
            else:
                d = -2
            self.score_d[pfad] = max(-10, min(20, self.score_d.get(pfad, 0) + d))
        self.prev, self.prev_weg = dict(self.werte), gesamtweg

    def pfad_dist(self):
        m = self.konfig.get("signal_dist", "Automatisch")
        if m != "Automatisch":
            return m
        kand = [(s, p) for p, s in self.score_d.items() if s >= 3]
        return max(kand)[1] if kand else None

    def pfad_speed(self):
        m = self.konfig.get("signal_speed", "Automatisch")
        if m != "Automatisch":
            return m
        dist = self.pfad_dist()
        best, best_s = None, None
        for p, s in self.score_v.items():
            if p == dist or s < 3:
                continue
            s2 = s + min(len(self.gesehen.get(p, ())) - 1, 4) * 3
            if dist is not None and _parent(p) == _parent(dist):
                s2 += 15
            if dist is not None and self.score_d.get(p, 0) >= 3:
                continue                          # selbst eine Entfernung
            if best_s is None or s2 > best_s:
                best, best_s = p, s2
        return best

    def lesen(self):
        """-> (geschwindigkeit m/s | None, entfernung m | None)"""
        ps, pd = self.pfad_speed(), self.pfad_dist()
        return self.werte.get(ps) if ps else None, self.werte.get(pd) if pd else None

    def tabelle(self):
        zeilen = []
        for pfad in sorted(self.raw):
            data = self.raw[pfad]
            if pfad in self.werte:
                v = self.werte[pfad]
                wert = f"{v:10.2f}  ({v * MS:6.1f} km/h)"
            else:
                wert = data[:16].hex(" ")
            zeilen.append((pfad, wert, self.score_d.get(pfad, 0), self.score_v.get(pfad, 0)))
        return zeilen


# ==========================================================================
# Auswertung (unabhängig von der GUI)
# ==========================================================================
class Zustand:
    def __init__(self, konfig=None):
        self.konfig = konfig if konfig is not None else Konfig.STANDARD.copy()
        self.sig = SignalErkennung(self.konfig)
        self.reset()

    def reset(self):
        self.v = self.gesamtweg = self.v_strecke = self.km = None
        self.uhr_digital = self.datum = None
        self.uhr_hms = [None, None, None]
        self.bauart = None
        self.einst = None
        self.zust_attrs = {}
        self.etcs_betr = None
        self.sifa = None
        self._zb_seit = {}
        self._hupe_zuletzt = -1e9
        self._taste_bis = 0.0
        self._pzb_taste = "Wachsam"
        self.zb_raw = None
        self.sig_raw = None
        self.fpl = None
        self.fpl_fehler = None
        self.zugnummer = None
        self.laufweg = Laufweg()
        self.gleis = GleisErkennung()
        self.connected_at = None
        self.sig.reset()
        self.sig_letzt = (None, None)     # (speed, dist) des nächsten Signals, letzter Stand
        self.sig_aktuell = None           # Geschwindigkeit des zuletzt passierten Signals (m/s)
        self.sig_aktuell_bekannt = False
        self.sig_anfahrt = None           # Signalgeschwindigkeit während der Annäherung
        self.sig_pass_weg = None          # Gesamtweg beim Passieren
        self.sig_art = ""                 # Einfahrsignal / Ausfahr-/Zwischensignal
        self.sig_strecke_tief = False
        self.sig_grund = ""               # Grund der Auflösung
        # PZB-Gleismagnete / Bremskurven
        self.magnete = []                 # zuletzt erkannte Magnete (neueste zuerst)
        self.kurven = {}                  # "1000"/"500" -> Kurvendaten
        self.kurve_letzte = None
        self.startprog = None             # Startprogramm / restriktiv nach Zwangsbremsung
        self._blink = {}                  # Zugartmelder O/M/U: Wert und letzter Wechsel
        self._wechsel_alt = False
        self.tasten = []                  # PZB-Tasten aus der Führerstandsbedienung
        self.bed_empfangen = False
        self._frei_neu = None             # unverarbeiteter Freitastendruck (Zeit)
        self._zb = None                   # letzte Zwangsbremsung {s, t, grund}
        self._zb_aktiv = False
        self._sp_bereit = None            # Ersatz: Startprogramm beim nächsten Anfahren
        self._sp_zs_prev = None
        self.bed_angefordert = getattr(self, "bed_angefordert", None)
        self._prev = {}
        self.la_datei = LaDatei()         # zusi_la.csv
        self.la_items = []                # La-Einträge auf dem aktuellen Fahrplan
        self.prog_empfangen = {}          # Programmdaten-IDs: (Bytes, Uhrzeit)
        self.la_roh = None                # La-Rohdatei (XML) von Zusi
        self.strnr_roh = None             # Streckennummerndatei (XML) von Zusi
        self._pzb_ids_gesehen = set()     # welche Indusi-Attribute das Fahrzeug je gesendet hat
        self._z_im_paket = False
        self._sch = {"ds": None, "sp": None}   # Schätzmodus: letzter Signalstand
        self.pzb_protokoll = []           # Änderungen der Indusi-Attribute (Diagnose)
        self._t_off, self._t_last = 0.0, None

    # --- Eingang ----------------------------------------------------------
    def update_ftd(self, ftd: Node):
        for aid, name in ((ID_GESCHWINDIGKEIT, "v"), (ID_GESAMTWEG, "gesamtweg"),
                          (ID_STRECKEN_VMAX, "v_strecke"), (ID_KM, "km"),
                          (ID_UHRZEIT_DIGITAL, "uhr_digital"), (ID_DATUM, "datum")):
            val = ftd.single(aid)
            if val is not None:
                setattr(self, name, val)
        for i, aid in enumerate((ID_UHR_STUNDE, ID_UHR_MINUTE, ID_UHR_SEKUNDE)):
            val = ftd.single(aid)
            if val is not None:
                self.uhr_hms[i] = val
        if ftd.child(ID_STATUS_SIFA) is not None:
            self.sifa = ftd.child(ID_STATUS_SIFA)
        zb = ftd.child(ID_STATUS_ZUGBEEINFLUSSUNG)
        if zb is not None:
            self.zb_raw = zb
            if zb.text(0x0001):
                if self.bauart and zb.text(0x0001) != self.bauart:
                    self._pzb_ids_gesehen = set()      # anderes Fahrzeug
                self.bauart = zb.text(0x0001)
            if zb.child(0x0002) is not None:
                self.einst = zb.child(0x0002)
            z = self._indusi_knoten(zb)
            self._z_im_paket = z is not None
            if z is not None:
                # Zusi schickt den Knoten immer vollständig: was fehlt, ist 0.
                neu = {aid: data for aid, data in z.attrs}
                for aid in set(neu) | set(self.zust_attrs):
                    alt_w, neu_w = self.zust_attrs.get(aid), neu.get(aid)
                    a_i = int.from_bytes(alt_w or b"", "little")
                    n_i = int.from_bytes(neu_w or b"", "little")
                    if a_i != n_i and len(neu_w or alt_w or b"") <= 2:
                        self.pzb_protokoll.append(
                            f"{self.uhrzeit_text() or '--:--:--'}  km {self.km if self.km is not None else 0:8.3f}"
                            f"  Attr {aid:04X} {PZB_ATTR_NAMEN.get(aid, '')}: {a_i} → {n_i}")
                del self.pzb_protokoll[:-300]
                self.zust_attrs = neu
                self._pzb_ids_gesehen.update(self.zust_attrs)
                self._blink_aktualisieren()
            if zb.child(0x0005) is not None:
                self.etcs_betr = zb.child(0x0005)
        sig = ftd.child(ID_STATUS_SIGNALE)
        if sig is not None:
            self.sig_raw = sig
            self.sig.update(sig, self.gesamtweg)
        self.laufweg.kalibrieren(self.fpl, self.km, self.gesamtweg)
        self._signal_passiert()
        self._signal_aufloesen()
        self._magnete_pruefen()

    def _signal_passiert(self):
        """
        Erkennt das Vorbeifahren am Hauptsignal (Entfernung springt nach oben).
        Übernommen wird die Geschwindigkeit, die WÄHREND DER ANNÄHERUNG an dieses
        Signal gemeldet wurde – nicht ein Wert, den Zusi evtl. schon für das
        folgende Signal schickt.
        """
        sp, ds = self.sig.lesen()
        lsp, lds = self.sig_letzt
        if ds is not None and lds is not None and lds < 600 and ds > lds + 100:
            v = self.sig_anfahrt if self.sig_anfahrt is not None else lsp
            self._signal_gesetzt(v)
            self.sig_anfahrt = None
        elif ds is not None and sp is not None and 15 <= ds <= 600:
            self.sig_anfahrt = sp
        if ds is not None:
            self.sig_letzt = (sp, ds)

    def _signal_gesetzt(self, v):
        self.sig_aktuell_bekannt = True
        self.sig_pass_weg = self.gesamtweg
        self.sig_strecke_tief = False
        self.sig_grund = ""
        if v is None or v < 0:
            self.sig_aktuell, self.sig_art = None, ""
            self.sig_grund = "Signal zeigte Fahrt ohne Beschränkung"
            return
        self.sig_aktuell = v
        # Einfahrsignal: Betriebsstelle/Halt liegt voraus -> gilt bis Halt bzw. nächstes Signal.
        # Sonst (Ausfahr-, Zwischen-, Abzweigsignal) -> gilt bis Ende Weichenbereich + Zuglänge.
        self.sig_art = "Ausfahr-/Zwischensignal"
        pos = self.laufweg.jetzt(self.gesamtweg)
        if self.fpl and pos is not None:
            for row in self.fpl.rows:
                d = row["L"] - pos
                if 0 < d <= 1500 and (row["ank"] or row["name"]):
                    self.sig_art = "Einfahrsignal"
                    break

    def _signal_aufloesen(self):
        if self.sig_aktuell is None:
            return
        vs = self.sig_aktuell * MS
        grund = None
        # 1) Zusi senkt die Streckengeschwindigkeit auf die Signalgeschwindigkeit
        #    und hebt sie danach wieder an -> Weichenbereich verlassen
        if self.v_strecke is not None and self.v_strecke > 0:
            st = self.v_strecke * MS
            if st <= vs + 1:
                self.sig_strecke_tief = True
            elif self.sig_strecke_tief:
                grund = "Streckengeschwindigkeit wieder höher"
        # 2) planmäßiger Halt: danach gilt das Ausfahrsignal
        pos = self.laufweg.jetzt(self.gesamtweg)
        if grund is None and self.v is not None and abs(self.v) < 0.3 and self.fpl and pos is not None:
            for row in self.fpl.rows:
                if row["ank"] and abs(row["L"] - pos) <= 300:
                    grund = f"Halt in {row['name'] or 'Bahnhof'}"
                    break
        # 3) Ausfahr-/Zwischensignal: Ende Weichenbereich + Zuglänge
        if (grund is None and self.sig_art != "Einfahrsignal" and self.sig_pass_weg is not None
                and self.gesamtweg is not None):
            if self.gesamtweg - self.sig_pass_weg >= WEICHENBEREICH_M + self.zuglaenge():
                grund = "Weichenbereich + Zuglänge durchfahren"
        if grund:
            self.sig_aktuell, self.sig_grund = None, grund

    def signal_rest(self):
        """Restweg bis zur Auflösung (nur Ausfahr-/Zwischensignal)."""
        if self.sig_aktuell is None or self.sig_art == "Einfahrsignal" or self.sig_pass_weg is None:
            return None
        return max(0.0, WEICHENBEREICH_M + self.zuglaenge() - (self.gesamtweg - self.sig_pass_weg))

    # --- PZB-Gleismagnete ---------------------------------------------------
    def _sim_t(self):
        """Simulationszeit in s (Zusi-Uhr, läuft bei Pause nicht weiter)."""
        if self.uhr_digital is None:
            return time.monotonic()
        t = (self.uhr_digital % 1.0) * 86400 + self._t_off
        if self._t_last is not None and t < self._t_last - 43200:   # Mitternacht
            self._t_off += 86400
            t += 86400
        self._t_last = t
        return t

    def gleis_wahl(self):
        """-> (gegengleis: bool, Text für die Anzeige). Die Erkennung läuft immer mit,
        eine Auswahl von Hand hat aber Vorrang."""
        strecke = self.v_strecke * MS if self.v_strecke and self.v_strecke > 0 else None
        self.gleis.update(self.fpl, self.laufweg.jetzt(self.gesamtweg), strecke,
                          self.gesamtweg, self.km, self.zuglaenge())
        wahl = self.konfig.get("gleis", "Automatisch")
        if wahl in ("Regelgleis", "Gegengleis"):
            erk = ("Gegengleis" if self.gleis.gegengleis else "Regelgleis") \
                if self.gleis.erkannt else "–"
            return wahl == "Gegengleis", f"{wahl} (von Hand gewählt, Erkennung: {erk})"
        return self.gleis.gegengleis, self.gleis.grund

    def zugart(self):
        z = self.einst.int(0x0001) if self.einst is not None else None
        return z if z in ZUGART_NAME else 4

    def pzb_system(self):
        """-> (Systemname, Beschreibung der Herkunft)"""
        wahl = self.konfig.get("pzb_system", "Automatisch")
        if wahl in PZB_SYSTEME:
            return wahl, "von Hand gewählt"
        name, erkannt = pzb_system_erkennen(self.bauart)
        if erkannt:
            return name, f"erkannt aus „{self.bauart}“"
        if self.bauart:
            return name, f"„{self.bauart}“ unbekannt – Standard PZB 90"
        return name, "keine Bauart gemeldet – Standard PZB 90"

    @staticmethod
    def _indusi_knoten(zb):
        """Knoten "Indusi-Betriebsdaten" = ausschließlich 0x0065/0x0003.
        Achtung: Zusi schickt bei Fahrzeugen mit ETCS die Teilknoten oft in
        getrennten Paketen (mal Indusi 0x0003, mal ETCS 0x0005). Der ETCS-Knoten
        benutzt dieselben Attributnummern mit ganz anderer Bedeutung
        (0x000A = Zielweg, 0x0009 = Zielgeschw. ...) und darf NIE als PZB
        gelesen werden. Fehlt 0x0003 im Paket, bleibt der letzte Stand gültig."""
        return zb.child(0x0003)

    def lm(self, name):
        """Leuchtmelder aus alter oder neuer Attribut-ID (0 = aus, 1 = an, 2 = blinkt)."""
        for aid in PZB_LM_IDS[name]:
            v = self.zi(aid)
            if v:
                return v
        return 0

    def pzb_datenquelle(self):
        """Welche PZB-Daten liefert das Fahrzeug? -> 'melder' | 'meldung' | 'hupe' | None"""
        g = self._pzb_ids_gesehen
        if g & {0x0005, 0x000A, 0x002F, 0x0033}:
            return "melder"
        if g & set(PZB_FLAG_IDS.values()):
            return "meldung"
        if 0x0009 in g:
            return "hupe"
        return None

    def pzb_schaetzen(self):
        """Schätzmodus: Das Fahrzeug liefert keinerlei PZB-Daten (typisch bei ETCS
        mit PZB als STM) -> Magnete werden aus den Signaldaten abgeleitet."""
        if self.konfig.get("pzb_schaetzen", "Automatisch") == "Aus":
            return False
        if self.pzb_datenquelle() is not None:
            return False
        if self.konfig.get("pzb_schaetzen") == "Immer":
            return True
        if self.connected_at is None or time.monotonic() - self.connected_at < 5:
            return False
        e = self.etcs_betr
        stm = e is not None and e.int(0x0001) == 1
        return stm or e is None

    def _magnet(self, typ):
        self.magnete.insert(0, {"typ": typ, "km": self.km, "uhr": self.uhrzeit_text(),
                                "v": abs(self.v) * MS if self.v is not None else None})
        del self.magnete[8:]

    def _kurve_starten(self, typ, quelle, geschaetzt=False):
        sys_name = self.pzb_system()[0]
        k = {"typ": typ, "s0": self.gesamtweg, "t0": self._sim_t(), "za": self.zugart(),
             "sys": sys_name, "ist": [], "ende": False, "quelle": quelle,
             "geschaetzt": geschaetzt, "restr": False, "kurz": False, "langsam_seit": None}
        if typ == "500":
            k1 = self.kurven.get("1000")
            if k1 is not None and k1.get("restr"):        # restriktiv schon aktiv
                k["restr"] = k["kurz"] = True
            sp = self.startprog
            if sp and not sp.get("ende"):
                self._startprog_beenden("500-Hz-Magnet beendet das Startprogramm")
        if PZB_SYSTEME[sys_name]["art"] == "weg":       # PZ 80: Programm aus Zug-vMax
            vz = self.zug_vmax_kmh() or 120.0
            k["v0"] = float(min(160, max(60, int(vz // 10) * 10)))
            if typ == "500":
                k["v0"] = PZ80_ZIEL_1000
        self.kurven[typ] = k

    def zug_vmax_kmh(self):
        if self.einst is not None:
            n = self.einst.path(0x0006)
            if n is not None and n.int(0x0004):
                return float(n.int(0x0004))
        return self.fpl.vmax_zug if self.fpl and self.fpl.vmax_zug else None

    def _magnete_pruefen(self):
        weg = self.gesamtweg
        zs = self.zi(0x0002)
        akt = {"lm1000": self.lm("lm1000"), "lm500": self.lm("lm500"),
               "befehl": self.lm("befehl"), "zw": self.zi(0x0003) or 0,
               "hupe": self.zi(0x0009) or 0,
               "s": self.zi(0x001F) or self.zi(0x003F) or 0}
        for typ, aid in PZB_FLAG_IDS.items():
            akt["f" + typ] = self.zi(aid) or 0
        p = self._prev or {k: 0 for k in akt}
        self._prev = akt
        zb_jetzt = bool(akt["zw"] or akt["s"])
        if zb_jetzt and not self._zb_aktiv and weg is not None:
            grund = (ZWANGSBREMSUNG_GRUND.get(akt["zw"], f"Code {akt['zw']}") if akt["zw"]
                     else "Melder S")
            self._zb = {"s": weg, "t": time.monotonic(), "grund": grund}
            for k in self.kurven.values():       # nach dem Halt restriktiv weiter
                k["restr_bei_halt"] = True
        self._zb_aktiv = zb_jetzt
        try:
            akt["frei"] = self._startprog_pruefen(akt, p, zs)
        except Exception:  # noqa: BLE001 – darf die übrige Auswertung nie stören
            self.startprog = None
            akt["frei"] = False
        # Nur bei ausgeschalteter/gestörter PZB keine Erkennung. Viele Fahrzeuge
        # (z. B. ETCS mit nationaler PZB-Funktion wie Trainguard Basic) melden den
        # Zustand 0x0002 nicht oder anders -> trotzdem auswerten.
        if zs in PZB_INAKTIV or weg is None:
            return
        steigt = lambda k: akt[k] and not p.get(k)
        # 1000 Hz: Melder, Meldung "Beeinflussung erfolgt" oder PZB-Hupe
        hupe_1000 = (akt["hupe"] == 1 and p.get("hupe") != 1 and not akt["lm1000"]
                     and "1000" not in self.kurven)
        if steigt("lm1000") or steigt("f1000") or hupe_1000:
            q = ("Leuchtmelder" if steigt("lm1000") else
                 "Beeinflussungsmeldung" if steigt("f1000") else "PZB-Hupe")
            self._magnet("1000 Hz" + ("" if q == "Leuchtmelder" else f" (über {q} erkannt)"))
            self._kurve_starten("1000", q)
        if steigt("lm500") or steigt("f500"):
            q = "Leuchtmelder" if steigt("lm500") else "Beeinflussungsmeldung"
            self._magnet("500 Hz" + ("" if q == "Leuchtmelder" else f" (über {q} erkannt)"))
            self._kurve_starten("500", q)
        if (akt["zw"] == 4 and p.get("zw") != 4) or (steigt("f2000") and not akt["befehl"]):
            self._magnet("2000 Hz – Halt überfahren (Zwangsbremsung)")
        if steigt("befehl") or (steigt("f2000") and akt["befehl"]):
            self._magnet("Befehl 40 – 2000 Hz mit Befehlstaste")
        if self.pzb_schaetzen():
            # ETCS mit PZB als STM: Zusi meldet keine PZB-Melder, setzt bei einer
            # PZB-Zwangsbremsung aber den Melder „S“. Nicht quittierter 1000-Hz-
            # Magnet -> Kurve rückwirkend (ca. 4 s vorher) starten, falls die
            # Schätzung ihn noch nicht erfasst hat.
            if steigt("s"):
                self._magnet("Zwangsbremsung (Melder S) – Magnet nicht quittiert")
                if "1000" not in self.kurven:
                    self._kurve_starten("1000", "Zwangsbremsung (Melder S)")
                    k = self.kurven.get("1000")
                    if k is not None and self.v is not None:
                        k["s0"] -= min(abs(self.v) * ZB_RUECKRECHNUNG_S, 200.0)
                        k["t0"] -= ZB_RUECKRECHNUNG_S
                        k["restr_bei_halt"] = True
            self._magnete_schaetzen()
        self._kurven_fortschreiben(akt)

    def _magnete_schaetzen(self):
        """Keine PZB-Daten vom Fahrzeug (ETCS mit PZB als STM): Magnete aus den
        Signaldaten ableiten. 1000 Hz am Vorsignal (Regelabstand 1000 m vor dem
        Hauptsignal) bei Halt erwarten oder Ankündigung ≤ 70 km/h bzw. 80/90 km/h
        bei zu hoher Geschwindigkeit; 500 Hz 250 m vor Halt oder < 40 km/h."""
        sp, ds = self.sig.lesen()
        alt_ds = self._sch["ds"]
        self._sch = {"ds": ds, "sp": sp}
        if sp is None or ds is None or ds < 0 or sp < 0:
            return
        neu = alt_ds is None or ds > alt_ds + 50          # neues Signal voraus
        v = abs(self.v) * MS if self.v is not None else 0.0
        kmh = sp * MS
        arm1000 = kmh < 0.5 or kmh <= 70.5 or (kmh <= 90.5 and v >= kmh + 15)
        if arm1000 and ds <= PZB_VORSIGNAL_M and (neu or alt_ds > PZB_VORSIGNAL_M) \
                and "1000" not in self.kurven and v > 1:
            self._magnet("1000 Hz (geschätzt aus Signal)")
            self._kurve_starten("1000", "Signaldaten (geschätzt)", geschaetzt=True)
        if kmh < 40 and ds <= PZB_500_VOR_M and not neu and alt_ds > PZB_500_VOR_M \
                and "500" not in self.kurven and v > 1:
            self._magnet("500 Hz (geschätzt aus Signal)")
            self._kurve_starten("500", "Signaldaten (geschätzt)", geschaetzt=True)

    # --- PZB-Tasten (Führerstandsbedienung) ------------------------------
    def update_bedienung(self, bed: Node):
        """DATA_OPERATION: Zusi meldet jede Betätigung im Führerstand. Ausgewertet
        werden nur die PZB-Tasten (Wachsam, Frei, Befehl), jeweils beim Drücken."""
        self.bed_empfangen = True
        for b in bed.all_children(0x0001):
            name = TASTE_KOMMANDOS.get(b.int(0x0002) or 0)
            if not name:
                continue
            jetzt = time.monotonic()
            zb = self._zb_aktiv
            self.tasten.insert(0, {"taste": name, "uhr": self.uhrzeit_text(), "t": jetzt,
                                   "km": self.km, "zb": zb})
            del self.tasten[20:]
            self._pzb_taste, self._taste_bis = name, jetzt + 2.0
            if name == "Frei" and not zb:
                self._frei_neu = jetzt          # wird bei der nächsten Auswertung verarbeitet

    def _freitaste_holen(self):
        """-> True, wenn seit dem letzten Aufruf die Freitaste gedrückt wurde
        (nicht zum Lösen einer Zwangsbremsung)."""
        t, self._frei_neu = self._frei_neu, None
        return t is not None

    # --- Zugartmelder / Wechselblinken -------------------------------------
    def _blink_aktualisieren(self):
        jetzt = time.monotonic()
        for name, ids in ZUGART_LM_IDS.items():
            val = None
            for aid in ids:
                if aid in self.zust_attrs:
                    val = self.zi(aid) or 0
                    break
            if val is None:
                continue
            st = self._blink.get(name)
            if st is None:
                self._blink[name] = {"v": val, "t": -1e9}
                continue
            if st["v"] == 2 and val != 2:
                st["t"] = -1e9                   # „blinkend“ ausdrücklich beendet
            elif (val > 0) != (st["v"] > 0):
                st["t"] = jetzt
            st["v"] = val

    def melder_blinkt(self, name):
        st = self._blink.get(name)
        return bool(st) and (st["v"] == 2 or time.monotonic() - st["t"] < BLINK_HALTE_S)

    def wechselblinken(self):
        """Wechselblinken der Zugartmelder 70 und 85 (restriktive Überwachung,
        Startprogramm). Fehlen die Zugartmelder, dient das Melderbild „restriktiv“
        von Zusi als Ersatz."""
        if self._blink:
            return self.melder_blinkt("O") and self.melder_blinkt("M")
        return (self.zi(0x000C) or 0) in (2, 3, 4)

    def _anzeige_bekannt(self):
        """Liefert das Fahrzeug Zugartmelder oder Melderbild?"""
        return bool(self._blink) or 0x000C in self._pzb_ids_gesehen

    # --- PZB-Startprogramm / restriktiv nach Zwangsbremsung -----------------
    def _startprog_starten(self, art, quelle):
        laenge = STARTPROG_M if art == "start" else ZB_RESTR_M
        self.startprog = {"art": art, "s0": self.gesamtweg, "quelle": quelle, "laenge": laenge,
                          "ende": False, "befreit": False, "ende_grund": "", "s": 0.0,
                          "ist": [], "ende_t": None}

    def _startprog_beenden(self, grund, befreit=False):
        sp = self.startprog
        if sp and not sp["ende"]:
            sp.update(ende=True, befreit=befreit, ende_grund=grund, ende_t=time.monotonic())

    def startprog_wirksam(self):
        sp = self.startprog
        return bool(sp) and not sp["ende"]

    def _startprog_pruefen(self, akt, p, zs):
        """Startprogramm der PZB 90 (Ril 483.0101): 45 km/h über 550 m bis zur
        Befreiung. Erkannt NUR am Wechselblinken der Zugartmelder 70/85, solange
        keine 1000-/500-Hz-Überwachung läuft. Blinkt es nach einer Zwangsbremsung
        ohne laufende Kurve, gilt „restriktiv nach Zwangsbremsung“ (45 km/h).
        Ende: Blinken hört auf, Freitaste, oder Weg abgefahren. Ein 500-Hz-Magnet
        beendet das Startprogramm (siehe _kurve_starten)."""
        sysd = PZB_SYSTEME[self.pzb_system()[0]]
        weg = self.gesamtweg
        frei = self._freitaste_holen()
        if not self.konfig.get("pzb_startprog", True) or not sysd.get("restriktiv") or weg is None:
            self.startprog = None
            return frei
        zs_alt, self._sp_zs_prev = self._sp_zs_prev, zs
        if zs in PZB_INAKTIV:
            self.startprog = None
            if self.v is not None and abs(self.v) < 0.5:
                self._sp_bereit = {"s": weg, "grund": "PZB eingeschaltet"}
            return frei
        sp = self.startprog
        if sp and sp["ende"] and time.monotonic() - sp["ende_t"] > KURVE_NACHLAUF_S:
            self.startprog = sp = None
        v = abs(self.v) * MS if self.v is not None else 0.0
        wechsel = self.wechselblinken()
        kurve = akt["lm1000"] or akt["lm500"] or "1000" in self.kurven or "500" in self.kurven
        if sp and not sp["ende"]:
            sp["s"] = weg - sp["s0"]
            sp["ist"].append((sp["s"], v))
            del sp["ist"][:-2000]
            name = "Startprogramm" if sp["art"] == "start" else "Restriktive Überwachung"
            if frei:
                self._startprog_beenden("befreit (Freitaste gedrückt)", True)
                frei = False
            elif not wechsel and not sp.get("ersatz"):
                self._startprog_beenden("Wechselblinken 70/85 hat aufgehört", True)
            elif sp.get("ersatz") and self._anzeige_bekannt() and not wechsel:
                self._startprog_beenden("Fahrzeug meldet kein Wechselblinken", True)
            elif sp["s"] >= sp["laenge"]:
                self._startprog_beenden(f"{sp['laenge']:.0f} m gefahren – {name} zu Ende")
            elif kurve and sp["art"] == "zb":
                self._startprog_beenden("1000-/500-Hz-Überwachung übernimmt")
        elif wechsel and not self._wechsel_alt and not kurve and not self._zb_aktiv:
            quelle = "Wechselblinken 70/85" if self._blink else "Melderbild restriktiv"
            zb = self._zb
            if zb and weg - zb["s"] < ZB_RESTR_M:
                self._startprog_starten("zb", f"{quelle} nach Zwangsbremsung ({zb['grund']})")
            else:
                self._startprog_starten("start", quelle)
        elif not self._anzeige_bekannt() and (sp is None or sp["ende"]):
            # Ersatz für Fahrzeuge, die keine Zugartmelder senden: Startprogramm
            # beim ersten Anfahren (> 5 km/h) nach dem Einschalten der PZB
            if zs == 5 and zs_alt in (4, 6, 7) and v < 1:
                self._sp_bereit = {"s": weg, "grund": "PZB nach Zugdateneingabe"}
            bereit = self._sp_bereit
            if bereit and v > 5.0:
                self._sp_bereit = None
                if not kurve:
                    art = "zb" if bereit.get("zb") else "start"
                    self._startprog_starten(art, f"Anfahren – {bereit['grund']} (Fahrzeug "
                                                 f"meldet kein Wechselblinken)")
                    if bereit["s"] is not None:
                        self.startprog["s0"] = min(self.startprog["s0"], bereit["s"])
                        self.startprog["s"] = weg - self.startprog["s0"]
                    self.startprog["ersatz"] = True
        if self._anzeige_bekannt():
            self._sp_bereit = None
        self._wechsel_alt = wechsel
        return frei

    def _kurven_fortschreiben(self, akt):
        weg, t = self.gesamtweg, self._sim_t()
        melder_bekannt = self.pzb_datenquelle() == "melder" and self._z_im_paket
        mb_bekannt = 0x000C in self._pzb_ids_gesehen
        za_bekannt = bool(self._blink)
        mb = self.zi(0x000C) or 0
        za_blinkt = any(self.melder_blinkt(n) for n in ("O", "M", "U"))
        wechsel = self.wechselblinken() if self._anzeige_bekannt() else False
        frei = akt.get("frei", False)
        sp, _ = self.sig.lesen()
        sig_frei = sp is not None and (sp < 0 or sp * MS > 90.5)
        for typ in ("1000", "500"):
            k = self.kurven.get(typ)
            if k is None:
                continue
            sysd = PZB_SYSTEME.get(k["sys"], PZB_SYSTEME["PZB 90"])
            s_rel = weg - k["s0"]
            t_rel = t - k["t0"]
            v_kmh = abs(self.v) * MS if self.v is not None else 0.0
            k["ist"].append((s_rel, v_kmh, t_rel))
            del k["ist"][:-3000]
            # restriktiv: Wechselblinken 70/85 vom Fahrzeug, Halt nach Zwangsbremsung,
            # sonst selbst bestimmt (< 10 km/h für 15 s innerhalb der 1000-Hz-Überwachung)
            if sysd["restriktiv"] and not k["restr"]:
                if wechsel and typ == "1000":
                    k["restr"], k["restr_grund"] = True, "Wechselblinken 70/85"
                elif k.get("restr_bei_halt") and v_kmh < 0.5:
                    k["restr"], k["restr_grund"] = True, "Halt nach Zwangsbremsung"
            if typ == "1000" and sysd["restriktiv"] and not self._anzeige_bekannt() \
                    and not k["restr"]:
                if v_kmh < RESTR_V_KMH:
                    if k["langsam_seit"] is None:
                        k["langsam_seit"] = t_rel
                    elif t_rel - k["langsam_seit"] >= RESTR_T_S:
                        k["restr"], k["restr_grund"] = True, "15 s unter 10 km/h"
                else:
                    k["langsam_seit"] = None
            if typ == "500" and sysd["restriktiv"] and not k["restr"]:
                k1 = self.kurven.get("1000")
                if (k1 is not None and k1.get("restr")) or (mb_bekannt and mb == 4) or wechsel:
                    k["restr"], k["restr_grund"] = True, "restriktiv"
                    k["kurz"] = s_rel <= 100.0      # restriktiv ab 0–100 m -> nur 200 m
            laenge = self.kurve_laenge(k)
            lm = akt["lm1000"] if typ == "1000" else akt["lm500"]
            grund = None
            if s_rel >= laenge:
                grund = f"Überwachungsweg zu Ende ({laenge:.0f} m)"
            elif sysd["art"] == "punkt":
                if typ == "1000" and t_rel > sysd["p1000"][k["za"]][1] + 2.0:
                    grund = f"Prüfung nach {sysd['p1000'][k['za']][1]} s erfolgt"
                elif typ == "500" and s_rel > 30.0:
                    grund = "Sofortprüfung erfolgt"
            elif typ == "1000" and sysd["befreien"] and s_rel >= sysd["befreien"] - 5:
                # ab 700 m erlischt der gelbe Melder selbsttätig; befreit ist erst,
                # wenn die Freitaste gedrückt wird bzw. Melderbild/Zugartmelder
                # nicht mehr blinken
                if frei:
                    grund = "befreit (Freitaste gedrückt)"
                elif k["quelle"] == "Leuchtmelder" and melder_bekannt and not lm:
                    if mb_bekannt:
                        if mb == 0:
                            grund = "befreit (Freitaste)"
                    elif za_bekannt:
                        if not za_blinkt:
                            grund = "befreit (Freitaste)"
                    else:
                        grund = "Leuchtmelder erloschen (Befreiung)"
                elif k["geschaetzt"] and sig_frei:
                    grund = "Signal zeigt Fahrt – vermutlich befreit"
            elif typ == "500" and v_kmh < 0.5 and s_rel > 5 and sysd["art"] == "weg":
                grund = "Stillstand (PZ 80 hebt 500 Hz auf)"
            if grund:
                k["ende"], k["ende_grund"] = True, grund
                k["ende_t"] = time.monotonic()
                self.kurve_letzte = k
                del self.kurven[typ]

    @staticmethod
    def kurve_laenge(k):
        sysd = PZB_SYSTEME.get(k.get("sys"), PZB_SYSTEME["PZB 90"])
        if k["typ"] == "1000":
            return sysd["w1000"]
        return 200.0 if k.get("kurz") else sysd["w500"]

    def v_ueberwachung(self, k, s_rel, t_rel):
        """Überwachungsgeschwindigkeit der laufenden Kurve (km/h).
        Bei Punktprüfung: die Prüfgeschwindigkeit, solange die Prüfung noch
        bevorsteht bzw. am Prüfpunkt; danach None (keine Überwachung mehr)."""
        sysd = PZB_SYSTEME.get(k.get("sys"), PZB_SYSTEME["PZB 90"])
        mb = self.zi(0x000C) or 0
        za = k["za"]
        if sysd["art"] == "punkt":
            if k["typ"] == "1000":
                v, T = sysd["p1000"][za]
                return float(v) if t_rel <= T + 1.0 else None
            return float(sysd["p500"][za]) if s_rel <= 30.0 else None
        if sysd["art"] == "weg":
            ziel = PZ80_ZIEL_1000 if k["typ"] == "1000" else PZ80_ZIEL_500
            if k["typ"] == "500":     # 60 -> 40 km/h über 250 m
                return pzb_v500_parabel(k.get("v0", 60.0), ziel, s_rel, sysd["w500"])
            return pz80_v(k.get("v0", 120.0), ziel, s_rel)
        if k["typ"] == "1000":
            if sysd["restriktiv"] and (mb in (2, 3) or k.get("restr")):
                return float(PZB_RESTRIKTIV)
            va, ve, T = sysd["k1000"][za]
            pl = sysd.get("plateau", 0.0)
            if t_rel <= pl:
                v = float(va)
            else:
                v = max(ve, va - (va - ve) * (t_rel - pl) / max(T - pl, 1.0))
            if self.startprog_wirksam():         # nicht befreites Startprogramm
                v = min(v, float(STARTPROG_V))
            return v
        if sysd["restriktiv"] and (mb == 4 or k.get("restr")):
            if za in (4, 5):                     # O: 45 -> 25 km/h über 153 m
                return pzb_v500_parabel(45.0, float(PZB_RESTRIKTIV_500), s_rel, PZB_500_RAMPE)
            return float(PZB_RESTRIKTIV_500)
        va, ve = sysd["k500"][za]
        return pzb_v500_parabel(va, ve, s_rel, sysd.get("rampe500", PZB_500_RAMPE))

    def kurve_daten(self):
        """Daten für die Bremskurven-Grafik: laufende Kurve, sonst das Startprogramm;
        eine beendete Kurve wird nur noch KURVE_NACHLAUF_S Sekunden gezeigt."""
        k = self.kurven.get("500") or self.kurven.get("1000")
        if k is None and self.startprog_wirksam():
            return self.startprog_daten()
        if k is None:
            k = self.kurve_letzte
            if k is not None and time.monotonic() - k.get("ende_t", 0.0) > KURVE_NACHLAUF_S:
                self.kurve_letzte = k = None
        if k is None:
            return self.startprog_daten() if self.startprog else None
        laufend = not k["ende"]
        typ, za = k["typ"], k["za"]
        sys_name = k.get("sys", "PZB 90")
        sysd = PZB_SYSTEME.get(sys_name, PZB_SYSTEME["PZB 90"])
        laenge = self.kurve_laenge(k)
        if k["ist"]:
            s_now, v_now, t_now = k["ist"][-1]
        else:
            s_now, v_now, t_now = 0.0, 0.0, 0.0
        zusatz = "" if sysd["gesichert"] else "  (Werte teils abgeleitet)"
        if k.get("geschaetzt"):
            zusatz += "  – GESCHÄTZT aus Signaldaten"
        kurve, punkte, rest_t = [], [], None
        zname = ZUGART_NAME.get(za, "?")
        if sysd["art"] == "punkt":
            if typ == "1000":
                vp, T = sysd["p1000"][za]
                s_T = None                                  # Ort der Prüfung
                for s_i, _, t_i in k["ist"]:
                    if t_i >= T:
                        s_T = s_i
                        break
                if s_T is None:                             # Prognose bei gleicher Geschw.
                    s_T = s_now + max(T - t_now, 0.0) * max(v_now / MS, 0.0)
                punkte.append((min(s_T, laenge), vp, f"Prüfung nach {T} s"))
                text = (f"1000 Hz · {sys_name} · Zugart {zname}: "
                        f"Prüfung nach {T} s auf ≤ {vp} km/h{zusatz}")
                rest_t = max(0.0, T - t_now)
            else:
                vp = sysd["p500"][za]
                punkte.append((0.0, vp, "Sofortprüfung"))
                text = (f"500 Hz · {sys_name} · Zugart {zname}: "
                        f"Sofortprüfung am Magneten ≤ {vp} km/h{zusatz}")
            va = ve = vp
            v_ue = self.v_ueberwachung(k, s_now, t_now)
            warn = (v_ue is not None and v_now > v_ue + 0.5
                    and (rest_t is None or rest_t <= 5.0))
        else:
            if typ == "1000" and sysd["art"] == "kurve":
                for s_i, _, t_i in k["ist"][::max(1, len(k["ist"]) // 300)]:
                    kurve.append((s_i, self.v_ueberwachung(k, s_i, t_i)))
                v_ms = max(v_now / MS, 1.0)
                s = s_now
                while s <= laenge:                   # Prognose bei gleicher Geschwindigkeit
                    kurve.append((s, self.v_ueberwachung(k, s, t_now + (s - s_now) / v_ms)))
                    s += 10
                va, ve, T = sysd["k1000"][za]
                text = (f"1000 Hz · {sys_name} · Zugart {zname}: {va} → {ve} km/h "
                        f"in {T} s, aktiv {laenge:.0f} m{zusatz}")
                if k.get("restr") or (sysd["restriktiv"] and (self.zi(0x000C) or 0) in (2, 3)):
                    text += f"  – RESTRIKTIV {PZB_RESTRIKTIV} km/h"
                    if k.get("restr_grund"):
                        text += f" ({k['restr_grund']})"
                    ve = PZB_RESTRIKTIV
                if self.startprog_wirksam():
                    text += f"  – Startprogramm {STARTPROG_V} km/h"
                    ve = min(ve, STARTPROG_V)
                rest_t = max(0.0, T - t_now)
            else:                                    # wegabhängig: 500 Hz bzw. PZ 80
                s = 0.0
                while s <= laenge:
                    kurve.append((s, self.v_ueberwachung(k, s, 0)))
                    s += 5
                if sysd["art"] == "weg":
                    va = k.get("v0", 120.0)
                    ve = PZ80_ZIEL_1000 if typ == "1000" else PZ80_ZIEL_500
                    text = (f"{typ} Hz · {sys_name} · Programm {int(va // 10):02d}: "
                            f"{va:.0f} → {ve:.0f} km/h über den Weg, aktiv {laenge:.0f} m{zusatz}")
                else:
                    va, ve = sysd["k500"][za]
                    if k.get("restr"):
                        va, ve = (45, PZB_RESTRIKTIV_500) if za in (4, 5) else \
                            (PZB_RESTRIKTIV_500, PZB_RESTRIKTIV_500)
                    text = (f"500 Hz · {sys_name} · Zugart {zname}: {va} → {ve} km/h "
                            f"in {sysd.get('rampe500', PZB_500_RAMPE):.0f} m, aktiv {laenge:.0f} m{zusatz}")
            v_ue = self.v_ueberwachung(k, s_now, t_now)
            warn = v_now > v_ue + 0.5
        return {"typ": typ, "laufend": laufend, "text": text, "laenge": laenge,
                "system": sys_name, "art": sysd["art"], "punkte": punkte,
                "befreien": sysd["befreien"] if typ == "1000" else None,
                "quelle": k.get("quelle", ""), "geschaetzt": k.get("geschaetzt", False),
                "kurve": kurve, "ist": [(a, b) for a, b, _ in k["ist"]],
                "s": s_now, "v": v_now, "v_ue": v_ue, "warn": laufend and warn,
                "v_start": va, "v_ende": ve, "rest_m": max(0.0, laenge - s_now),
                "rest_t": rest_t, "ende_grund": k.get("ende_grund", "")}

    def startprog_daten(self):
        """Grafikdaten für das PZB-Startprogramm (45 km/h über 550 m)."""
        sp = self.startprog
        if not sp:
            return None
        v_now = abs(self.v) * MS if self.v is not None else 0.0
        laufend = not sp["ende"]
        L = sp["laenge"]
        if sp["art"] == "start":
            text = (f"PZB-Startprogramm · {STARTPROG_V} km/h über {L:.0f} m "
                    f"(bis zur Befreiung mit der Freitaste) – erkannt über: {sp['quelle']}")
        else:
            text = (f"PZB restriktiv nach Zwangsbremsung · {STARTPROG_V} km/h "
                    f"(bis Freitaste bzw. Ende des Wechselblinkens) – {sp['quelle']}")
        return {"typ": "start", "laufend": laufend, "text": text, "laenge": L,
                "system": self.pzb_system()[0], "art": "start", "punkte": [],
                "befreien": None, "quelle": sp["quelle"], "geschaetzt": False,
                "kurve": [(0.0, float(STARTPROG_V)), (L, float(STARTPROG_V))],
                "ist": list(sp["ist"]), "s": sp["s"], "v": v_now, "v_ue": float(STARTPROG_V),
                "warn": laufend and v_now > STARTPROG_V + 0.5,
                "v_start": STARTPROG_V, "v_ende": STARTPROG_V,
                "rest_m": max(0.0, L - sp["s"]), "rest_t": None,
                "ende_grund": sp["ende_grund"]}

    def update_prog(self, prog: Node):
        for aid, data in prog.attrs:
            self.prog_empfangen[aid] = (len(data or b""), self.uhrzeit_text() or time.strftime("%H:%M:%S"))
        for aid, name in ((0x0014, "la_roh"), (0x0015, "strnr_roh")):
            d = prog.attr(aid)
            if d:
                setattr(self, name, d.rstrip(b"\x00"))
        if prog.text(0x0002):
            self.zugnummer = prog.text(0x0002)
        raw = prog.attr(0x0004)
        if raw:
            try:
                self.fpl = Buchfahrplan(raw.rstrip(b"\x00"))
                self.fpl_fehler = None
            except Exception as e:  # noqa: BLE001
                self.fpl, self.fpl_fehler = None, f"Buchfahrplan nicht lesbar: {e}"
            self.laufweg = Laufweg()
            self.gleis = GleisErkennung()
            spaet = self.connected_at and time.monotonic() - self.connected_at > 3
            if spaet and self.gesamtweg is not None:
                self.laufweg.offset = self.gesamtweg
            self.laufweg.kalibrieren(self.fpl, self.km, self.gesamtweg)
            self.la_neu_zuordnen()
            if self.v is None or abs(self.v) < 0.5:          # Fahrplan im Stand begonnen
                self._sp_bereit = {"s": self.gesamtweg, "grund": "Fahrtbeginn"}
            self.sig_aktuell, self.sig_aktuell_bekannt = None, False
            self.sig_anfahrt, self.sig_grund = None, ""

    def la_neu_zuordnen(self):
        try:
            self.la_items = la_zuordnen(self.fpl, self.la_datei.eintraege)
        except Exception:  # noqa: BLE001 – La darf die Anzeige nie stören
            self.la_items = []

    def _la_auswerten(self, r, pos, gegengleis):
        """La aus zusi_la.csv: 2 km vorher ankündigen, in der Stelle begrenzen."""
        aktiv = None
        zl = self.zuglaenge()
        for it in self.la_items:
            if it["gleis"] == "Gegengleis" and not gegengleis:
                continue
            if it["gleis"] == "Regelgleis" and gegengleis:
                continue
            d = it["von"] - pos
            if it["v"]:
                if 0 < d <= VORSCHAU_SPEED_M:
                    r["vorschau"].append((d, it["v"], f"La km {it['km']}"))
                if it["von"] <= pos and pos - zl <= it["bis"]:
                    if aktiv is None or it["v"] < aktiv["v"]:
                        aktiv = it
            elif -30 <= d <= VORSCHAU_SPEED_M:
                wo = f"in {d / 1000:.1f} km " if d > 0 else ""
                r["info"].append(f"La-Hinweis {wo}(km {it['km']}): {it['text']}")
        return aktiv

    # --- Helfer -----------------------------------------------------------
    def zi(self, aid):
        d = self.zust_attrs.get(aid)
        return int.from_bytes(d, "little") if d else None

    def zf(self, aid):
        d = self.zust_attrs.get(aid)
        return struct.unpack("<f", d[:4])[0] if d and len(d) >= 4 else None

    def zs(self, aid):
        d = self.zust_attrs.get(aid)
        return d.decode("cp1252", "replace").strip("\x00 ") if d else ""

    def zuglaenge(self):
        if self.einst is not None:
            n = self.einst.path(0x0006)
            if n is not None and n.int(0x0003):
                return float(n.int(0x0003))
        return 0.0

    def uhrzeit_text(self):
        if self.uhr_digital is not None:
            sek = int(round((self.uhr_digital % 1.0) * 86400)) % 86400
            return f"{sek // 3600:02d}:{sek % 3600 // 60:02d}:{sek % 60:02d}"
        h, m, s = self.uhr_hms
        if m is not None:
            return f"{int(h or 0) % 24:02d}:{int(m) % 60:02d}:{int(s or 0) % 60:02d}"
        return None

    def datum_text(self):
        if self.datum is None or self.datum <= 0:
            return ""
        import datetime
        try:
            d = datetime.date(1899, 12, 30) + datetime.timedelta(days=int(self.datum))
            return d.strftime("%d.%m.%Y")
        except (OverflowError, ValueError):
            return ""

    # --- Berechnung -------------------------------------------------------
    def auswerten(self):
        k = self.konfig
        la_beachten = k.get("la_beachten", True)
        gegengleis, gleis_info = self.gleis_wahl()
        r = {"info": [], "warnung": [], "vorschau": [], "halt": None, "halt_weiter": None,
             "caps": [], "la": None}
        r["v_ist"] = abs(self.v) * MS if self.v is not None else None
        r["km"] = self.km
        r["uhr"], r["datum"] = self.uhrzeit_text(), self.datum_text()
        strecke = self.v_strecke * MS if self.v_strecke and self.v_strecke > 0 else None

        zug_vmax = None
        if self.einst is not None:
            n = self.einst.path(0x0006)
            if n is not None and n.int(0x0004):
                zug_vmax = float(n.int(0x0004))
        if zug_vmax is None and self.fpl and self.fpl.vmax_zug:
            zug_vmax = self.fpl.vmax_zug

        if self.bauart:
            r["info"].append(f"Zugbeeinflussung: {self.bauart}")

        # ---- Zustand / Zwangsbremsung -------------------------------------
        zs = self.zi(0x0002)
        if zs is not None:
            r["info"].append(f"Zustand: {ZUGSICHERUNG_TEXT.get(zs, zs)}")
        zw = self.zi(0x0003)
        hupe = self.zi(0x0009)
        sifa_hupe = self.sifa.int(0x0003) if self.sifa is not None else None
        jetzt = time.monotonic()
        if hupe == 1:
            self._hupe_zuletzt = jetzt
        # Mögliche Zwangsbremsmeldungen sammeln. Beim Drücken der Wachsamkeits-
        # taste melden manche Fahrzeuge (z. B. Trainguard Basic) kurzzeitig
        # Hupe=2 oder einen Grund-Code. Deshalb: kurz nach einer Hupe zunächst
        # als Tastendruck werten; erst wenn die Meldung länger anhält, ist es
        # eine echte Zwangsbremsung.
        quellen = {}
        if zw:
            quellen["zw"] = self.zs(0x0004) or ZWANGSBREMSUNG_GRUND.get(zw, f"Code {zw}")
        elif self.zi(0x001F) or self.zi(0x003F):
            e = self.etcs_betr
            stm = e is not None and e.int(0x0001) == 1
            quellen["s"] = "PZB über ETCS-STM (Melder S)" if stm else "Melder S"
        # Hupe-Wert 2 meldet Zusi beim Betätigen einer PZB-Taste (nicht als Zwangs-
        # bremsung). Welche Taste: bei Befehl leuchtet gleichzeitig der Melder „Befehl 40“.
        if hupe == 2 and not self.bed_empfangen:
            self._pzb_taste = "Befehl" if (self.zi(0x000B) or 0) else "Wachsam"
            self._taste_bis = jetzt + 2.0
        if sifa_hupe == 2:
            quellen["sifa"] = "Sifa"
        for k in list(self._zb_seit):
            if k not in quellen:
                del self._zb_seit[k]
        taste = False
        for k, grund in quellen.items():
            seit = self._zb_seit.setdefault(k, jetzt)
            nach_hupe = (jetzt - self._hupe_zuletzt) < WACHSAM_FENSTER_S or k == "sifa"
            if nach_hupe and jetzt - seit < ZB_BESTAETIGUNG_S:
                taste = True
            else:
                r["warnung"].append(f"ZWANGSBREMSUNG – {grund}")
        if taste and hupe != 2 and not self.bed_empfangen:
            self._pzb_taste = "Wachsam"
            self._taste_bis = jetzt + 2.0
        if self._taste_bis > jetzt and not r["warnung"]:
            r["info"].append(f"✔ PZB {self._pzb_taste}-Taste betätigt")
        if hupe == 1 and not r["warnung"]:
            r["warnung"].append("PZB-Hupe: Wachsamkeitstaste betätigen!")

        zb_fuehrt = None       # (km/h, Text) – LZB/ETCS führt
        # ---- ETCS ----------------------------------------------------------
        e = self.etcs_betr
        if e is not None:
            lvl, mod = e.int(0x0001), e.int(0x0002)
            mod_txt = ETCS_MODUS[mod] if mod is not None and mod < len(ETCS_MODUS) else "?"
            if lvl in (2, 3, 4, 5):
                r["info"].append(f"ETCS {ETCS_LEVEL.get(lvl)} / {mod_txt}")
                soll = e.single(0x000D)
                if mod in ETCS_HALT:
                    zb_fuehrt = (0.0, f"ETCS {mod_txt}")
                elif mod == 5:                                   # UN: nur Vmax-Überwachung
                    if soll is not None and soll > 0:
                        r["caps"].append((soll * MS, "ETCS UN"))
                elif mod in ETCS_UEBERWACHT and soll is not None and soll >= 0:
                    zb_fuehrt = (soll * MS, f"ETCS {mod_txt}")
                zv, zw_ = e.single(0x0009), e.single(0x000A)
                if zv is not None and zv >= 0 and zw_ is not None and zw_ >= 0:
                    r["vorschau"].append((zw_, zv * MS, "ETCS Ziel"))
            elif lvl == 1:
                r["info"].append("ETCS STM (nationales System)")
            if e.int(0x0003):
                r["warnung"].append(f"ETCS-Bremsung – {e.text(0x0004) or e.int(0x0003)}")
            # Vorschaupunkte (Strecke, Signale) – auch für Langsamfahrstellen
            for p in e.all_children(0x0012):
                pv, pd = p.single(0x0002), p.single(0x0003)
                if pv is None or pv < 0 or pd is None or pd < 0:
                    continue
                herkunft = p.int(0x0001)
                label = VORSCHAU_HERKUNFT.get(herkunft, "Vorschau")
                if herkunft == 1 and self.fpl and self.laufweg.jetzt(self.gesamtweg) is not None:
                    fv = self.fpl.vmax_bei(self.laufweg.jetzt(self.gesamtweg) + pd, gegengleis)
                    if fv is not None and pv * MS < fv - 0.5:
                        label = "Langsamfahrstelle"
                r["vorschau"].append((pd, pv * MS, label))

        # ---- LZB -----------------------------------------------------------
        lzb = self.zi(0x000D)
        if zb_fuehrt is None and lzb:
            r["info"].append(LZB_TEXT.get(lzb, f"LZB {lzb}"))
            if lzb in (2, 3):
                zb_fuehrt = (0.0, LZB_TEXT[lzb])
            elif lzb in (1, 5):
                soll, ziel, weg = self.zf(0x0021), self.zf(0x0022), self.zf(0x0023)
                if soll is not None and soll >= 0:
                    zb_fuehrt = (soll * MS, "LZB V-soll")
                if ziel is not None and ziel >= 0 and weg is not None and weg >= 0:
                    r["vorschau"].append((weg, ziel * MS, "LZB Ziel"))

        # ---- PZB (überwacht nur -> Obergrenze) -----------------------------
        schaetzen = self.pzb_schaetzen()
        if zb_fuehrt is None and zs not in PZB_INAKTIV and \
                (zs is not None or self.zust_attrs or schaetzen or self.kurven):
            zugart = self.einst.int(0x0001) if self.einst is not None else None
            werte = PZB_WERTE.get(zugart)
            if werte is None and schaetzen:
                werte = PZB_WERTE[self.zugart()]          # Zugart unbekannt -> O
            mb = self.zi(0x000C) or 0
            lm1000, lm500 = self.lm("lm1000"), self.lm("lm500")
            befehl = self.lm("befehl")
            sys_name, sys_herkunft = self.pzb_system()
            sysd = PZB_SYSTEME[sys_name]
            r["info"].append(f"Bremskurven: {sysd['info']} ({sys_herkunft})")
            quelle = self.pzb_datenquelle()
            if schaetzen:
                r["info"].append("PZB-Daten fehlen (z. B. ETCS mit PZB als STM) – "
                                 "Magnete werden aus den Signaldaten geschätzt")
            elif quelle in ("meldung", "hupe"):
                r["info"].append("PZB-Magnete über " + ("Beeinflussungsmeldung" if quelle == "meldung"
                                                       else "PZB-Hupe") + " erkannt")
            if werte:
                name, vmax, v1000, v500 = werte
                if sysd["art"] == "punkt":
                    v1000, v500 = sysd["p1000"][zugart or 4][0], sysd["p500"][zugart or 4]
                elif sysd["art"] == "kurve":
                    v1000, v500 = sysd["k1000"][zugart or 4][1], sysd["k500"][zugart or 4][1]
                else:
                    v1000, v500 = PZ80_ZIEL_1000, PZ80_ZIEL_500
                txt = [f"PZB Zugart {name}" + (" (angenommen)" if zugart not in PZB_WERTE else "")]
                if sysd["vmax"] and sysd["art"] != "weg":
                    r["caps"].append((vmax, f"PZB Zugart {name}"))
                for typ, label in (("1000", "PZB 1000 Hz"), ("500", "PZB 500 Hz")):
                    k = self.kurven.get(typ)
                    if k and k["ist"]:
                        s_rel, _, t_rel = k["ist"][-1]
                        v_ue = self.v_ueberwachung(k, s_rel, t_rel)
                        if v_ue is not None:
                            art = "-Prüfung" if sysd["art"] == "punkt" else "-Kurve"
                            if k.get("geschaetzt"):
                                art += " (geschätzt)"
                            r["caps"].append((v_ue, label + art))
                            txt.append(f"{typ} Hz")
                if "1000" not in self.kurven and (lm1000 or mb in (1, 3)) and sysd["art"] != "punkt":
                    r["caps"].append((v1000, "PZB 1000 Hz")); txt.append("1000 Hz")
                if "500" not in self.kurven and (lm500 or mb == 4) and sysd["art"] != "punkt":
                    r["caps"].append((v500, "PZB 500 Hz")); txt.append("500 Hz")
                if self.startprog_wirksam():
                    spd = self.startprog
                    lbl = "PZB-Startprogramm" if spd["art"] == "start" else "PZB restriktiv nach Zwangsbremsung"
                    r["caps"].append((STARTPROG_V, lbl))
                    txt.append(f"{lbl[4:]} {STARTPROG_V} km/h noch "
                               f"{max(0.0, spd['laenge'] - spd['s']):.0f} m")
                    r["startprog"] = dict(spd)
                elif sysd["restriktiv"] and mb in (2, 3):
                    r["caps"].append((PZB_RESTRIKTIV, "PZB restriktiv")); txt.append("restriktiv")
                if sysd["restriktiv"] and mb == 4:
                    r["caps"].append((PZB_RESTRIKTIV_500, "PZB restriktiv 500 Hz"))
                if befehl:
                    r["caps"].append((PZB_BEFEHL, "PZB Befehl 40")); txt.append("Befehl")
                r["info"].append(" · ".join(txt))
            elif zugart == 1:
                r["info"].append("PZB: Zugart noch nicht festgelegt")

        # ---- Signal --------------------------------------------------------
        sp, ds = self.sig.lesen()
        r["signal"] = (sp, ds)
        if sp is not None and sp >= 0 and ds is not None and ds >= 0:
            r["vorschau"].append((ds, sp * MS, "Hauptsignal"))
        sig_kmh = self.sig_aktuell * MS if self.sig_aktuell is not None else None

        # ---- Buchfahrplan --------------------------------------------------
        pos = self.laufweg.jetzt(self.gesamtweg)
        r["pos"] = pos
        r["gleis"] = gleis_info
        fpl_kmh = None
        if self.fpl and pos is not None:
            werte = [v for v in (self.fpl.vmax_bei(pos, gegengleis),
                                 self.fpl.vmax_bei(pos - self.zuglaenge(), gegengleis))
                     if v is not None]
            if werte:
                fpl_kmh = min(werte)
                if zug_vmax:
                    fpl_kmh = min(fpl_kmh, zug_vmax)
            self._fpl_vorschau(r, pos, zug_vmax, gegengleis)
            self._fpl_halt(r, pos)
        la_aktiv = None
        if self.fpl and pos is not None and (self.konfig or {}).get("la_datei", True) and self.la_items:
            la_aktiv = self._la_auswerten(r, pos, gegengleis)

        # ---- Rangfolge -----------------------------------------------------
        zb_txt = None
        if zb_fuehrt:
            zb_txt = f"{zb_fuehrt[0]:.0f} ({zb_fuehrt[1]})"
        elif r["caps"]:
            v, q = min(r["caps"])
            zb_txt = f"max. {v:.0f} ({q})"
        r["rang"] = [
            ("1. Zugsicherung", zb_txt),
            ("2. Signal", self._signal_text(sig_kmh)),
            ("3. Buchfahrplan", f"{fpl_kmh:.0f}" if fpl_kmh is not None else None),
            ("4. Strecke", f"{strecke:.0f}" if strecke is not None else None),
        ]

        if zb_fuehrt is not None:
            v_erl, quelle = zb_fuehrt
        else:
            basis = None
            if sig_kmh is not None:
                basis = (sig_kmh, "Signal")
            if fpl_kmh is not None and (basis is None or fpl_kmh < basis[0]):
                basis = (fpl_kmh, "Buchfahrplan")
            if basis is None and strecke is not None:
                basis = (min(strecke, zug_vmax) if zug_vmax else strecke, "Strecke")
            if (la_beachten and basis and basis[1] != "Strecke" and strecke is not None
                    and strecke < basis[0] - 0.5):
                r["la"] = (f"Strecke meldet {strecke:.0f} km/h statt {basis[0]:.0f} km/h "
                           "– vermutlich Langsamfahrstelle")
                basis = (strecke, "Langsamfahrstelle")
            if la_aktiv is not None and (basis is None or la_aktiv["v"] < basis[0] + 0.5):
                basis = (la_aktiv["v"], "La")
                grund = f" ({la_aktiv['grund']})" if la_aktiv["grund"] else ""
                r["la"] = f"La {la_aktiv['v']:.0f} km/h, km {la_aktiv['km']}{grund}"
            kandidaten = ([basis] if basis else []) + r["caps"]
            if kandidaten:
                v_erl, quelle = min(kandidaten, key=lambda x: x[0])
            else:
                v_erl, quelle = None, ""
        r["v_erlaubt"], r["quelle"] = v_erl, quelle

        r["vorschau"] = sorted((x for x in r["vorschau"] if x[0] <= VORSCHAU_SPEED_M),
                               key=lambda x: x[0])
        r["kurve"] = self.kurve_daten()
        r["pzb_daten"] = self.pzb_daten_text()
        r["magnete"] = list(self.magnete)
        return r

    def pzb_daten_text(self):
        """Welche PZB-Daten kommen von Zusi an? (für die Fehlersuche)"""
        if self.zb_raw is None:
            return "Zusi sendet keinen Knoten 'Status Zugbeeinflussung'."
        sys_name, herkunft = self.pzb_system()
        teile = [f"Bauart: {self.bauart or '?'}", f"Kurven: {sys_name} ({herkunft})"]
        q = self.pzb_datenquelle()
        teile.append("Magnet-Erkennung: " + {"melder": "Leuchtmelder", "meldung": "Beeinflussungsmeldung",
                                             "hupe": "nur PZB-Hupe"}.get(q, "keine PZB-Daten")
                     + (" → Schätzung aus Signaldaten" if self.pzb_schaetzen() else ""))
        namen = ((0x0002, "Zustand"), (0x0005, "LM 1000 Hz"), (0x002F, "LM 1000 Hz neu"),
                 (0x000A, "LM 500 Hz"), (0x0033, "LM 500 Hz neu"), (0x000B, "LM Befehl"),
                 (0x0034, "LM Befehl neu"), (0x002C, "1000 Hz erfolgt"), (0x002D, "500 Hz erfolgt"),
                 (0x002E, "2000 Hz erfolgt"), (0x0009, "Hupe"), (0x000C, "Melderbild"))
        for aid, name in namen:
            if aid in self.zust_attrs:
                teile.append(f"{name}: {self.zi(aid)}")
            elif aid in self._pzb_ids_gesehen:
                teile.append(f"{name}: 0")
            elif aid in (0x0002, 0x0005, 0x000A, 0x0009):
                teile.append(f"{name}: fehlt")
        if self.etcs_betr is not None:
            lvl, mod = self.etcs_betr.int(0x0001), self.etcs_betr.int(0x0002)
            teile.append(f"ETCS: Level {ETCS_LEVEL.get(lvl, lvl)} / Modus "
                         f"{ETCS_MODUS[mod] if mod is not None and mod < len(ETCS_MODUS) else mod}")
        if self.sifa is not None:
            teile.append(f"Sifa LM/Hupe: {self.sifa.int(0x0002)}/{self.sifa.int(0x0003)}")
        teile.append(f"ZB-Grund: {self.zi(0x0003) if 0x0003 in self.zust_attrs else 'fehlt'}")
        return " · ".join(teile)

    def _signal_text(self, sig_kmh):
        if sig_kmh is not None:
            rest = self.signal_rest()
            if self.sig_art == "Einfahrsignal":
                return f"{sig_kmh:.0f} (Einfahrsignal, bis Halt/nächstes Signal)"
            return f"{sig_kmh:.0f} ({self.sig_art}, noch {rest:.0f} m)" if rest is not None \
                else f"{sig_kmh:.0f}"
        if self.sig_aktuell_bekannt:
            return f"aufgehoben – {self.sig_grund}" if self.sig_grund else "frei"
        return None

    def _fpl_vorschau(self, r, pos, zug_vmax, gegengleis):
        fpl = self.fpl
        cap = (lambda v: min(v, zug_vmax)) if zug_vmax else (lambda v: v)
        aktuell = None
        for row in fpl.rows:
            if row["vmax"] is None or not fpl.gilt_fuer(row, gegengleis):
                continue
            d = row["L"] - pos
            v = cap(row["vmax"])
            if d <= 0:
                aktuell = v
                continue
            if d > VORSCHAU_SPEED_M:
                if r.get("fpl_naechste") is None and v != aktuell:
                    r["fpl_naechste"] = (d, v)
                break
            if aktuell is None or abs(v - aktuell) > 0.5:
                r["vorschau"].append((d, v, "Buchfahrplan"))
            aktuell = v

    def _fpl_halt(self, r, pos):
        for row in self.fpl.rows:
            if not row["ank"]:
                continue
            d = row["L"] - pos
            if d < -30:
                continue
            info = (max(d, 0.0), row["name"] or "Halt",
                    Buchfahrplan.uhrzeit(row["ank"]), Buchfahrplan.uhrzeit(row["abf"]))
            if d <= VORSCHAU_HALT_M:
                r["halt"] = info
            else:
                r["halt_weiter"] = info
            break

    def diagnose_text(self):
        z = []
        z.append(f"Zusi-Tacho {CLIENT_VERSION} – Diagnose {time.strftime('%Y-%m-%d %H:%M:%S')}")
        z.append(f"Gesamtweg {self.gesamtweg}  km {self.km}  Laufweg {self.laufweg.jetzt(self.gesamtweg)}"
                 f"  kalibriert {self.laufweg.kalibriert}  Zuglänge {self.zuglaenge()}")
        z.append(f"Strecke {self.v_strecke}  Uhr {self.uhrzeit_text()}  Datum {self.datum_text()}")
        z.append(f"Gleis: Auswahl {self.konfig.get('gleis', 'Automatisch')}  "
                 f"Erkennung {'Gegengleis' if self.gleis.gegengleis else 'Regelgleis'}"
                 f" (sicher: {self.gleis.erkannt}) – {self.gleis.grund}")
        z.append(f"Signal: Pfad Geschw. {self.sig.pfad_speed()}  Pfad Entf. {self.sig.pfad_dist()}"
                 f"  Pakete {self.sig.empfangen}  aktuell {self.sig_aktuell}")
        z.append(f"Signal aktuell: {self.sig_aktuell} ({self.sig_art}) Grund: {self.sig_grund}")
        z.append("Magnete: " + "; ".join(f"{m['typ']} km {m['km']} {m['uhr']}" for m in self.magnete))
        z.append("")
        z.append("--- Status Signale: Werte / Punkte Entfernung / Punkte Geschw. ---")
        for p, w, sd, sv in self.sig.tabelle():
            z.append(f"{p:24} {w:34} D={sd:3d} V={sv:3d}")
        z.append("")
        z.append("--- Status Signale (roh) ---")
        z += self.sig_raw.dump() if self.sig_raw else ["(nie empfangen)"]
        z.append("")
        z.append("--- PZB-Ereignisprotokoll (Änderungen Indusi-Betriebsdaten 0x0065/0x0003) ---")
        z += self.pzb_protokoll or ["(keine Änderungen empfangen)"]
        z.append("")
        z.append("--- Status Zugbeeinflussung (roh) ---")
        z += self.zb_raw.dump() if self.zb_raw else ["(nie empfangen)"]
        z.append("")
        z.append("--- Status Sifa (roh) ---")
        z += self.sifa.dump() if self.sifa else ["(nie empfangen)"]
        z.append("")
        if self.fpl:
            z.append(f"--- Buchfahrplan {self.fpl.zug}: {len(self.fpl.rows)} Zeilen ---")
            z.append("XML-Elemente: " + ", ".join(self.fpl.tags))
            z.append(self.fpl.raw.decode("utf-8", "replace"))
        else:
            z.append(f"--- Buchfahrplan: {self.fpl_fehler or 'nicht empfangen'} ---")
        z.append("")
        sp = self.startprog
        z.append("--- PZB-Startprogramm ---")
        z.append("aus (Einstellung)" if not self.konfig.get("pzb_startprog", True) else
                 "nicht aktiv" if not sp else
                 f"{'Startprogramm' if sp['art'] == 'start' else 'restriktiv nach ZB'} · "
                 f"Quelle: {sp['quelle']} · gefahren {sp['s']:.0f} m · "
                 + (f"beendet: {sp['ende_grund']}" if sp["ende"] else "wirksam (45 km/h)"))
        z.append("Zugartmelder: " + (" · ".join(
            f"{n}={self._blink[n]['v']}{' (blinkt)' if self.melder_blinkt(n) else ''}"
            for n in ("O", "M", "U") if n in self._blink) or "nicht gemeldet")
            + f" · Wechselblinken: {'ja' if self.wechselblinken() else 'nein'}")
        z.append("Letzte Zwangsbremsung: " + (f"{self._zb['grund']}" if self._zb else "–"))
        z.append("PZB-Tasten (Führerstandsbedienung): " + (
            ", ".join(f"{t['uhr'] or ''} {t['taste']}{' (ZB lösen)' if t['zb'] else ''}"
                      for t in self.tasten[:8]) or "keine") if self.bed_empfangen
            else "PZB-Tasten: Zusi hat keine Bedienungsdaten gesendet")
        z.append(f"--- La-Datei: {self.la_datei.pfad} ---")
        if self.la_datei.fehler:
            z.append("Fehler: " + self.la_datei.fehler)
        z.append(f"{len(self.la_datei.eintraege)} Einträge, auf diesem Fahrplan: {len(self.la_items)}")
        pos = self.laufweg.jetzt(self.gesamtweg)
        for it in self.la_items:
            ab = f"{it['von'] - pos:8.0f} m" if pos is not None else "       ?"
            z.append(f"  Nr {it['nr']:>3} {it['strecke']:5} km {it['km']:14} Laufweg {it['von']:8.0f}–{it['bis']:8.0f}"
                     f"  Abstand {ab}  {('%.0f km/h' % it['v']) if it['v'] else 'Hinweis'}"
                     f"  {it['gleis']}  {it['text'] or it['grund']}")
        z.append("")
        z += self.la_diagnose()
        return "\n".join(z)

    @staticmethod
    def _xml_uebersicht(raw):
        """Elementnamen mit Anzahl – zeigt den Aufbau einer unbekannten XML-Datei."""
        try:
            root = ET.fromstring(raw.decode("utf-8-sig", "replace").encode("utf-8"))
        except Exception as e:  # noqa: BLE001
            return f"(nicht als XML lesbar: {e})"
        zaehler = {}
        for el in root.iter():
            zaehler[el.tag] = zaehler.get(el.tag, 0) + 1
        return "XML-Elemente: " + ", ".join(f"{k} ×{v}" for k, v in zaehler.items())

    def la_diagnose(self, max_zeichen=40000):
        z = ["--- Programmdaten empfangen (ID: Bytes, Uhrzeit) ---"]
        namen = {0x0001: "Zugdatei", 0x0002: "Zugnummer", 0x0003: "Ladepause",
                 0x0004: "Buchfahrplan-XML", 0x0014: "La-Rohdatei-XML",
                 0x0015: "Streckennummern-XML"}
        if self.prog_empfangen:
            for aid, (n, uhr) in sorted(self.prog_empfangen.items()):
                z.append(f"  {aid:04X} {namen.get(aid, '?'):22s} {n:8d} Bytes  {uhr}")
        else:
            z.append("  (noch nichts empfangen)")
        for titel, raw in (("La-Rohdatei (XML, ID 0x0014)", self.la_roh),
                           ("Streckennummerndatei (XML, ID 0x0015)", self.strnr_roh)):
            z.append("")
            if not raw:
                z.append(f"--- {titel}: nicht empfangen ---")
                continue
            z.append(f"--- {titel}: {len(raw)} Bytes ---")
            z.append(self._xml_uebersicht(raw))
            text = raw.decode("utf-8-sig", "replace")
            z.append(text[:max_zeichen])
            if len(text) > max_zeichen:
                z.append(f"… gekürzt – vollständig in der beim Speichern mitgeschriebenen .xml-Datei")
        return z


# ==========================================================================
# Signalbilder aus Signalgeschwindigkeit ableiten
# ==========================================================================
def signal_kategorie(sp_ms, v_strecke_kmh=None):
    """-> ("dunkel"|"frei"|"halt"|"v", km/h)
    Zusi überträgt das echte Signalbild nicht, nur die Geschwindigkeit:
    <0 = keine Beschränkung, 0 = Halt, >0 = Beschränkung."""
    if sp_ms is None:
        return "dunkel", None
    if sp_ms < 0:
        return "frei", None
    kmh = sp_ms * MS
    if kmh < 0.5:
        return "halt", 0.0
    # Jede positive Signalgeschwindigkeit ist eine Beschränkung durch das Signal
    # (Hp2 / Ks1+Zs3 / Hl-Langsamfahrt) – auch wenn sie zufällig der
    # Streckenhöchstgeschwindigkeit entspricht. "Fahrt frei" nur bei Wert < 0.
    return "v", kmh


def _ziffer(kmh):
    return max(1, min(16, int(round(kmh / 10))))


def signalbilder(stil, sp_ms, v_strecke_kmh=None):
    """
    Liefert (haupt, vor) als dicts mit
      lampen: {lampe: "an" | "blink"}, zs: Kennziffer oder None, text,
      bei Formsignalen zusätzlich Flügel-/Scheibenstellung.
    Das Vorsignal kündigt das Bild des nächsten Hauptsignals an.
    """
    kat, kmh = signal_kategorie(sp_ms, v_strecke_kmh)
    if kat == "dunkel":
        leer = {"lampen": {}, "zs": None, "text": "keine Daten", "dunkel": True}
        return dict(leer), dict(leer)
    z = _ziffer(kmh) if kat == "v" else None
    kmh_txt = f"{z * 10} km/h" if z else ""

    if stil == "Ks":
        if kat == "halt":
            h = {"lampen": {"rot": "an"}, "text": "Hp 0 – Halt"}
            v = {"lampen": {"gelb": "an"}, "text": "Ks 2 – Halt erwarten"}
        elif kat == "frei":
            h = {"lampen": {"gruen": "an"}, "text": "Ks 1 – Fahrt"}
            v = {"lampen": {"gruen": "an"}, "text": "Ks 1 – Fahrt erwarten"}
        else:
            h = {"lampen": {"gruen": "an"}, "zs": z, "text": f"Ks 1 + Zs 3 – {kmh_txt}"}
            v = {"lampen": {"gruen": "blink"}, "zs": z,
                 "text": f"Ks 1 blinkend + Zs 3v – {kmh_txt} erwarten"}

    elif stil == "H/V Licht":
        if kat == "halt":
            h = {"lampen": {"rot": "an"}, "text": "Hp 0 – Halt"}
            v = {"lampen": {"gelb_or": "an", "gelb_ul": "an"}, "text": "Vr 0 – Halt erwarten"}
        elif kat == "frei":
            h = {"lampen": {"gruen": "an"}, "text": "Hp 1 – Fahrt"}
            v = {"lampen": {"gruen_or": "an", "gruen_ul": "an"}, "text": "Vr 1 – Fahrt erwarten"}
        else:
            zs = None if z == 4 else z
            h = {"lampen": {"gruen": "an", "gelb": "an"}, "zs": zs,
                 "text": "Hp 2 – Langsamfahrt" + (f" + Zs 3 – {kmh_txt}" if zs else " (40 km/h)")}
            v = {"lampen": {"gruen_or": "an", "gelb_ul": "an"}, "zs": zs,
                 "text": "Vr 2 – Langsamfahrt erwarten" + (f" + Zs 3v – {kmh_txt}" if zs else "")}

    elif stil == "Form (Flügel)":
        if kat == "halt":
            h = {"lampen": {"rot": "an"}, "fluegel1": "waag", "fluegel2": "senk",
                 "text": "Hp 0 – Halt"}
            v = {"lampen": {"gelb_or": "an", "gelb_ul": "an"}, "scheibe": "senk",
                 "fluegel": "senk", "text": "Vr 0 – Halt erwarten"}
        elif kat == "frei":
            h = {"lampen": {"gruen": "an"}, "fluegel1": "schraeg", "fluegel2": "senk",
                 "text": "Hp 1 – Fahrt"}
            v = {"lampen": {"gruen_or": "an", "gruen_ul": "an"}, "scheibe": "waag",
                 "fluegel": "senk", "text": "Vr 1 – Fahrt erwarten"}
        else:
            h = {"lampen": {"gruen": "an", "gelb": "an"}, "fluegel1": "schraeg",
                 "fluegel2": "schraeg",
                 "text": f"Hp 2 – Langsamfahrt (Zusi: {kmh_txt}, i. d. R. 40 km/h)"}
            v = {"lampen": {"gruen_or": "an", "gelb_ul": "an"}, "scheibe": "senk",
                 "fluegel": "schraeg", "text": "Vr 2 – Langsamfahrt erwarten"}

    else:  # Hl
        # Oberer Lichtpunkt (Vorsignalteil) des Hauptsignals hängt vom
        # übernächsten Signal ab -> nicht bekannt, angenommen: Fahrt erwarten (grün)
        if kat == "halt":
            h = {"lampen": {"rot": "an"}, "text": "Hl 13 – Halt"}
            v = {"lampen": {"gelb1": "an"}, "text": "Hl 10 – Halt erwarten"}
        elif kat == "frei":
            h = {"lampen": {"gruen": "an"}, "text": "Hl 1 – Fahrt mit Höchstgeschwindigkeit"}
            v = {"lampen": {"gruen": "an"}, "text": "Hl 1 – Fahrt erwarten"}
        elif kmh >= 90:
            h = {"lampen": {"gruen": "an", "streifen_gruen": "an"},
                 "text": "Hl 2 – 100 km/h"}
            v = {"lampen": {"gruen": "blink"}, "text": "Hl 4 – 100 km/h erwarten"}
        elif kmh >= 50:
            h = {"lampen": {"gruen": "an", "gelb2": "an", "streifen_gelb": "an"},
                 "text": "Hl 3b – 60 km/h"}
            v = {"lampen": {"gelb1": "blink"}, "text": "Hl 7 – 40/60 km/h erwarten"}
        else:
            h = {"lampen": {"gruen": "an", "gelb2": "an"}, "text": "Hl 3a – 40 km/h"}
            v = {"lampen": {"gelb1": "blink"}, "text": "Hl 7 – 40/60 km/h erwarten"}
        if kat == "v":
            h["text"] += f"  (Zusi: {kmh:.0f} km/h)"

    h.setdefault("zs", None)
    v.setdefault("zs", None)
    return h, v


# ==========================================================================
# GUI
# ==========================================================================
BG, PANEL, FG, DIM = "#111418", "#1c2128", "#e6edf3", "#7d8590"
ROT, ORANGE, GRUEN, BLAU, GELB = "#f85149", "#d29922", "#3fb950", "#4ea1ff", "#f0b429"


def meter(d):
    return f"{d:,.0f} m".replace(",", ".")


if tk is not None:

    class Panel(tk.Frame):
        def __init__(self, master, title):
            super().__init__(master, bg=PANEL, padx=16, pady=10)
            tk.Label(self, text=title, bg=PANEL, fg=DIM,
                     font=("Segoe UI", 12)).pack(anchor="w")

    class SpeedPanel(Panel):
        def __init__(self, master, title, color, size=48):
            super().__init__(master, title)
            row = tk.Frame(self, bg=PANEL)
            row.pack(anchor="w")
            self.value = tk.Label(row, text="–", bg=PANEL, fg=color,
                                  font=("Consolas", size, "bold"), width=4, anchor="e")
            self.value.pack(side="left")
            tk.Label(row, text="km/h", bg=PANEL, fg=DIM,
                     font=("Segoe UI", 14)).pack(side="left", anchor="s", pady=10)
            self.sub = tk.Label(self, text="", bg=PANEL, fg=DIM,
                                font=("Segoe UI", 11), justify="left")
            self.sub.pack(anchor="w")
            self.base = color

        def set(self, text, color=None, sub=None):
            self.value.config(text=text, fg=color or self.base)
            if sub is not None:
                self.sub.config(text=sub)

    class CountdownPanel(Panel):
        """Große Zielanzeige + heruntergezählte Meter + Balken."""

        def __init__(self, master, title, window_m, color):
            super().__init__(master, title)
            self.window = window_m
            self.color = color
            top = tk.Frame(self, bg=PANEL)
            top.pack(fill="x")
            self.big = tk.Label(top, text="–", bg=PANEL, fg=color,
                                font=("Consolas", 30, "bold"), anchor="w")
            self.big.pack(side="left")
            self.dist = tk.Label(top, text="", bg=PANEL, fg=FG,
                                 font=("Consolas", 30, "bold"), anchor="e")
            self.dist.pack(side="right")
            self.sub = tk.Label(self, text="", bg=PANEL, fg=DIM,
                                font=("Segoe UI", 11), justify="left", anchor="w")
            self.sub.pack(fill="x")
            self.bar = tk.Canvas(self, height=10, bg="#30363d", highlightthickness=0)
            self.bar.pack(fill="x", pady=(6, 0))

        def set(self, big, dist_m=None, sub="", color=None):
            self.big.config(text=big, fg=color or self.color)
            self.dist.config(text=meter(dist_m) if dist_m is not None else "")
            self.sub.config(text=sub)
            self.bar.delete("all")
            if dist_m is not None:
                w = max(self.bar.winfo_width(), 1)
                f = 1 - min(max(dist_m / self.window, 0), 1)
                self.bar.create_rectangle(0, 0, w * f, 10, fill=color or self.color, width=0)

    class SignalCanvas(tk.Canvas):
        """Zeichnet Haupt- oder Vorsignal für Ks, H/V Licht, Form (Flügel) und Hl."""

        W, H = 160, 330
        AUS = "#2a2a2a"
        FARBEN = {"rot": ("#ff2a1a", "#5a120c"), "gruen": ("#2bff6a", "#0d4a22"),
                  "gelb": ("#ffb300", "#5a3d00"), "weiss": ("#ffffff", "#555555")}

        def __init__(self, master):
            super().__init__(master, width=self.W, height=self.H, bg=PANEL,
                             highlightthickness=0)
            self.phase = True

        # ---------------- Grundelemente ----------------
        def _lampe(self, x, y, r, farbe, modus):
            an = modus == "an" or (modus == "blink" and self.phase)
            if an:
                hell, glow = self.FARBEN[farbe]
                self.create_oval(x - r - 6, y - r - 6, x + r + 6, y + r + 6, fill=glow, width=0)
                self.create_oval(x - r, y - r, x + r, y + r, fill=hell, outline="#000", width=2)
                self.create_oval(x - r / 3, y - r / 2, x, y - r / 6, fill="#ffffff", width=0)
            else:
                self.create_oval(x - r, y - r, x + r, y + r, fill=self.AUS,
                                 outline="#444", width=2)

        def _schirm(self, x0, y0, x1, y1, rad=14):
            pts = [x0 + rad, y0, x1 - rad, y0, x1, y0, x1, y0 + rad, x1, y1 - rad, x1, y1,
                   x1 - rad, y1, x0 + rad, y1, x0, y1, x0, y1 - rad, x0, y0 + rad, x0, y0]
            self.create_polygon(pts, smooth=True, fill="#0b0b0b", outline="#3a3a3a", width=2)

        def _mast(self, x, y_top, breite=6):
            self.create_rectangle(x - breite, y_top, x + breite, self.H,
                                  fill="#8a8f96", width=0)

        def _mastschild(self, x, y):
            for i, c in enumerate(("#ffffff", "#d0021b", "#ffffff")):
                self.create_rectangle(x - 11, y + i * 14, x + 11, y + (i + 1) * 14,
                                      fill=c, outline="#222")

        def _ne2(self, x, y):
            """Vorsignaltafel Ne 2: weiße Tafel mit zwei schwarzen Keilen."""
            self.create_rectangle(x - 13, y, x + 13, y + 46, fill="#f4f4f4", outline="#222")
            self.create_polygon(x - 9, y + 4, x + 9, y + 4, x, y + 21, fill="#111")
            self.create_polygon(x - 9, y + 42, x + 9, y + 42, x, y + 25, fill="#111")

        def _zs3(self, x, y, ziffer, vor=False):
            """Zs 3 (Spitze unten, weiße Ziffer) bzw. Zs 3v (Spitze oben, gelbe Ziffer)."""
            if vor:
                self.create_polygon(x, y, x + 24, y + 40, x - 24, y + 40, fill="#0b0b0b",
                                    outline="#3a3a3a", width=2)
                ty, col = y + 26, "#ffb300"
            else:
                self.create_polygon(x - 24, y, x + 24, y, x, y + 40, fill="#0b0b0b",
                                    outline="#3a3a3a", width=2)
                ty, col = y + 15, "#ffffff"
            if ziffer is not None:
                self.create_text(x, ty, text=str(ziffer), fill=col,
                                 font=("Consolas", 17, "bold"))

        @staticmethod
        def _dreh(pts, px, py, grad):
            import math
            a = math.radians(grad)
            ca, sa = math.cos(a), math.sin(a)
            out = []
            for x, y in pts:
                dx, dy = x - px, y - py
                out += [px + dx * ca + dy * sa, py - dx * sa + dy * ca]
            return out

        def _fluegel(self, px, py, grad, vor=False):
            """Formsignalflügel am Drehpunkt (px,py); grad: 0 = waagerecht nach rechts,
            45 = schräg aufwärts, -45 = schräg abwärts, -90 = senkrecht hängend."""
            L, b = 66, 6
            if vor:   # Vorsignalflügel: gelb, schwarzer/weißer Rand, Pfeilspitze
                pts = [(px, py - b), (px + L - 12, py - b), (px + L, py),
                       (px + L - 12, py + b), (px, py + b)]
                self.create_polygon(self._dreh(pts, px, py, grad), fill="#ffb300",
                                    outline="#ffffff", width=3)
                self.create_polygon(self._dreh(pts, px, py, grad), fill="",
                                    outline="#111", width=1)
            else:     # Hauptsignalflügel: weiß mit rotem Rand, runde Scheibe am Ende
                pts = [(px, py - b), (px + L - 14, py - b), (px + L - 14, py + b), (px, py + b)]
                self.create_polygon(self._dreh(pts, px, py, grad), fill="#ffffff",
                                    outline="#d0021b", width=3)
                cx, cy = self._dreh([(px + L - 4, py)], px, py, grad)
                self.create_oval(cx - 12, cy - 12, cx + 12, cy + 12, fill="#ffffff",
                                 outline="#d0021b", width=3)
                self.create_oval(cx - 6, cy - 6, cx + 6, cy + 6, fill="#d0021b", width=0)
            self.create_oval(px - 4, py - 4, px + 4, py + 4, fill="#333", width=0)

        # ---------------- Signaltypen ----------------
        def zeichne(self, stil, art, bild):
            self.delete("all")
            L = bild.get("lampen", {})
            getattr(self, "_" + {"Ks": "ks", "H/V Licht": "hv", "Form (Flügel)": "form",
                                 "Hl": "hl"}[stil] + "_" + art)(bild, L)
            if bild.get("dunkel"):
                self.create_text(self.W - 22, self.H - 30, text="?", fill=DIM,
                                 font=("Segoe UI", 20, "bold"))

        def _ks_haupt(self, b, L):
            cx = self.W / 2
            self._mast(cx, 60)
            self._mastschild(cx, self.H - 70)
            self._zs3(cx, 10, b["zs"])
            self._schirm(cx - 45, 62, cx + 45, 205)
            self._lampe(cx - 30, 78, 5, "weiss", None)
            self._lampe(cx, 112, 17, "rot", L.get("rot"))
            self._lampe(cx - 22, 165, 17, "gruen", L.get("gruen"))
            self._lampe(cx + 22, 165, 17, "gelb", L.get("gelb"))

        def _ks_vor(self, b, L):
            cx = self.W / 2
            self._mast(cx, 60)
            self._ne2(cx, self.H - 80)
            self._schirm(cx - 42, 60, cx + 42, 160)
            self._lampe(cx - 28, 76, 5, "weiss", None)          # Zusatzlicht
            self._lampe(cx - 18, 105, 16, "gruen", L.get("gruen"))
            self._lampe(cx + 18, 135, 16, "gelb", L.get("gelb"))
            self._zs3(cx, 168, b["zs"], vor=True)

        def _hv_haupt(self, b, L):
            cx = self.W / 2
            self._mast(cx, 60)
            self._mastschild(cx, self.H - 70)
            self._zs3(cx, 10, b["zs"])
            self._schirm(cx - 38, 62, cx + 38, 235)
            self._lampe(cx, 95, 17, "gruen", L.get("gruen"))
            self._lampe(cx, 148, 17, "rot", L.get("rot"))
            self._lampe(cx, 201, 17, "gelb", L.get("gelb"))

        def _hv_vor(self, b, L):
            cx = self.W / 2
            self._mast(cx, 60)
            self._ne2(cx, self.H - 80)
            # zwei nach rechts steigende Lichtpunkte, je Gelb- und Grünoptik
            self._schirm(cx - 50, 60, cx + 50, 175)
            self._lampe(cx + 10, 85, 13, "gelb", L.get("gelb_or"))
            self._lampe(cx + 36, 85, 13, "gruen", L.get("gruen_or"))
            self._lampe(cx - 36, 150, 13, "gelb", L.get("gelb_ul"))
            self._lampe(cx - 10, 150, 13, "gruen", L.get("gruen_ul"))
            self._zs3(cx, 185, b["zs"], vor=True)

        def _form_haupt(self, b, L):
            mx = 50
            self._mast(mx, 25, 5)
            for y in range(40, self.H, 22):          # Gittermast andeuten
                self.create_line(mx - 5, y, mx + 5, y + 11, fill="#5d6268")
                self.create_line(mx + 5, y, mx - 5, y + 11, fill="#5d6268")
            self.create_rectangle(mx - 12, 20, mx + 12, 26, fill="#5d6268", width=0)
            # Flügel 1 (oben) und Flügel 2 (unten, gekuppelt für Hp 2)
            g1 = 45 if b.get("fluegel1") == "schraeg" else 0
            g2 = 45 if b.get("fluegel2") == "schraeg" else -90
            self._fluegel(mx, 55, g1)
            self._fluegel(mx, 140, g2)
            # Laternen (Nachtzeichen) links am Mast
            self.create_rectangle(mx - 40, 62, mx - 12, 120, fill="#0b0b0b", outline="#3a3a3a")
            self._lampe(mx - 26, 78, 9, "rot", L.get("rot"))
            self._lampe(mx - 26, 104, 9, "gruen", L.get("gruen"))
            self.create_rectangle(mx - 40, 148, mx - 12, 176, fill="#0b0b0b", outline="#3a3a3a")
            self._lampe(mx - 26, 162, 9, "gelb", L.get("gelb"))

        def _form_vor(self, b, L):
            mx = 50
            self._mast(mx, 40, 5)
            self._ne2(mx, self.H - 80)
            # Scheibe: senkrecht (Vr 0 / Vr 2) oder waagerecht geklappt (Vr 1)
            sx, sy, r = mx + 40, 80, 34
            if b.get("scheibe") == "waag":
                self.create_oval(sx - r, sy - 5, sx + r, sy + 5, fill="#ffb300",
                                 outline="#111", width=2)
            else:
                self.create_oval(sx - r, sy - r, sx + r, sy + r, fill="#ffffff",
                                 outline="#111", width=2)
                self.create_oval(sx - r + 5, sy - r + 5, sx + r - 5, sy + r - 5,
                                 fill="#111", width=0)
                self.create_oval(sx - r + 10, sy - r + 10, sx + r - 10, sy + r - 10,
                                 fill="#ffb300", width=0)
            self.create_line(mx, sy, sx - (r if b.get("scheibe") != "waag" else 0), sy,
                             fill="#5d6268", width=4)
            # Zusatzflügel: senkrecht hängend oder schräg nach rechts abwärts (Vr 2)
            self._fluegel(mx, 150, -45 if b.get("fluegel") == "schraeg" else -90, vor=True)
            # Laternen: zwei nach rechts steigende Lichter
            self.create_rectangle(mx - 44, 120, mx - 8, 200, fill="#0b0b0b", outline="#3a3a3a")
            self._lampe(mx - 18, 138, 8, "gelb" if L.get("gelb_or") else "gruen",
                        L.get("gelb_or") or L.get("gruen_or"))
            self._lampe(mx - 34, 180, 8, "gelb" if L.get("gelb_ul") else "gruen",
                        L.get("gelb_ul") or L.get("gruen_ul"))

        def _hl_haupt(self, b, L):
            cx = self.W / 2
            self._mast(cx, 60)
            self._mastschild(cx, self.H - 64)
            self._schirm(cx - 44, 30, cx + 44, 250)
            # oben: Vorsignalteil (Gelb 1, Grün), unten: Hauptsignalteil (Rot, Gelb 2)
            self._lampe(cx - 20, 62, 15, "gelb", L.get("gelb1"))
            self._lampe(cx + 20, 62, 15, "gruen", L.get("gruen"))
            self._lampe(cx, 125, 16, "rot", L.get("rot"))
            self._lampe(cx, 180, 16, "gelb", L.get("gelb2"))
            # Lichtstreifen (gelb = 60 km/h, grün = 100 km/h)
            for i, (key, farbe) in enumerate((("streifen_gelb", "gelb"),
                                              ("streifen_gruen", "gruen"))):
                y = 216 + i * 16
                an = L.get(key)
                col = self.FARBEN[farbe][0] if an else self.AUS
                self.create_rectangle(cx - 34, y, cx + 34, y + 9, fill=col, outline="#444")

        def _hl_vor(self, b, L):
            cx = self.W / 2
            self._mast(cx, 60)
            self._ne2(cx, self.H - 80)
            self._schirm(cx - 40, 60, cx + 40, 125)
            self._lampe(cx - 18, 92, 15, "gelb", L.get("gelb1"))
            self._lampe(cx + 18, 92, 15, "gruen", L.get("gruen"))

    class SignalPanel(Panel):
        def __init__(self, master, on_change, stil_start="Ks"):
            super().__init__(master, "Nächstes Hauptsignal mit Vorsignal (abgeleitet)")
            sel = tk.Frame(self, bg=PANEL)
            sel.pack(anchor="w", pady=(0, 6))
            tk.Label(sel, text="Signalsystem:", bg=PANEL, fg=DIM).pack(side="left")
            self.stil = tk.StringVar(
                value=stil_start if stil_start in SIGNAL_STILE else SIGNAL_STILE[0])
            ttk.Combobox(sel, textvariable=self.stil, values=SIGNAL_STILE, width=14,
                         state="readonly").pack(side="left", padx=6)
            self.stil.trace_add("write", lambda *_: on_change())
            self.dist = tk.Label(sel, text="", bg=PANEL, fg=FG,
                                 font=("Consolas", 22, "bold"))
            self.dist.pack(side="right")

            row = tk.Frame(self, bg=PANEL)
            row.pack(fill="x")
            self.cv, self.lbl = {}, {}
            for art, titel in (("vor", "Vorsignal"), ("haupt", "Hauptsignal")):
                col = tk.Frame(row, bg=PANEL, padx=8)
                col.pack(side="left", fill="y")
                tk.Label(col, text=titel, bg=PANEL, fg=DIM,
                         font=("Segoe UI", 11, "bold")).pack()
                self.cv[art] = SignalCanvas(col)
                self.cv[art].pack()
                self.lbl[art] = tk.Label(col, text="–", bg=PANEL, fg=FG, wraplength=170,
                                         font=("Segoe UI", 11, "bold"), justify="center")
                self.lbl[art].pack(pady=(4, 0))
            tk.Label(self, text="Zusi meldet nur die Geschwindigkeit am nächsten Hauptsignal – "
                                "das Bild wird daraus abgeleitet (ohne Zs 1/Zs 7, Kennlicht, "
                                "übernächstes Signal).",
                     bg=PANEL, fg=DIM, font=("Segoe UI", 9), wraplength=380,
                     justify="left").pack(anchor="w", pady=(6, 0))
            self.hinweis = tk.Label(self, text="", bg=PANEL, fg=ORANGE,
                                    font=("Segoe UI", 10, "bold"), anchor="w")
            self.hinweis.pack(anchor="w")
            self.bilder = None
            self.blinkt = False

        def set(self, sp_ms, dist_m, v_strecke_kmh):
            stil = self.stil.get()
            h, v = signalbilder(stil, sp_ms, v_strecke_kmh)
            self.bilder = (stil, h, v)
            self.blinkt = any(m == "blink" for b in (h, v) for m in b["lampen"].values())
            self._zeichnen()
            for art, b in (("haupt", h), ("vor", v)):
                farbe = DIM
                if "rot" in b["lampen"]:
                    farbe = ROT
                elif any(k.startswith("gelb") for k in b["lampen"]):
                    farbe = GELB
                elif b["lampen"]:
                    farbe = GRUEN
                self.lbl[art].config(text=b["text"], fg=farbe)
            self.dist.config(text=f"Hauptsignal in {meter(dist_m)}"
                             if dist_m is not None and dist_m >= 0 and sp_ms is not None else "")

        def _zeichnen(self):
            if not self.bilder:
                return
            stil, h, v = self.bilder
            self.cv["haupt"].zeichne(stil, "haupt", h)
            self.cv["vor"].zeichne(stil, "vor", v)

        def blink(self, phase):
            for c in self.cv.values():
                c.phase = phase
            if self.blinkt:
                self._zeichnen()

    class KurvenPanel(Panel):
        """PZB-Gleismagnete und Grafik der Überwachungs-/Bremskurve."""

        H = 230

        def __init__(self, master):
            super().__init__(master, "PZB – Gleismagnete und Bremskurve")
            self.kopf = tk.Label(self, text="Noch kein Gleismagnet erkannt", bg=PANEL, fg=FG,
                                 font=("Segoe UI", 12, "bold"), anchor="w", justify="left")
            self.kopf.pack(fill="x")
            self.werte = tk.Label(self, text="", bg=PANEL, fg=DIM, font=("Consolas", 11),
                                  anchor="w", justify="left")
            self.werte.pack(fill="x")
            self.cv = tk.Canvas(self, height=self.H, bg="#0d1117", highlightthickness=0)
            self.cv.pack(fill="x", pady=(6, 4))
            self.liste = tk.Label(self, text="", bg=PANEL, fg=DIM, font=("Segoe UI", 10),
                                  anchor="w", justify="left", wraplength=580)
            self.liste.pack(fill="x")

        def set(self, k, magnete, pzb_daten=""):
            zeilen = []
            for m in magnete[:5]:
                km = f"km {m['km']:.3f}".replace(".", ",") if m["km"] is not None else ""
                v = f"{m['v']:.0f} km/h" if m["v"] is not None else ""
                zeilen.append(f"• {m['typ']:<12}  {km}  {m['uhr'] or ''}  {v}")
            self.liste.config(text=(("Zuletzt überfahrene Magnete:\n" + "\n".join(zeilen) + "\n")
                                    if zeilen else "") + f"Empfangene PZB-Daten: {pzb_daten}")
            self.cv.delete("all")
            if not k and magnete:
                self.kopf.config(text="Keine PZB-Überwachung aktiv", fg=DIM)
                self.werte.config(text="Die letzte Bremskurve ist nach Ablauf ihres "
                                       "Überwachungswegs bzw. ihrer Prüfzeit beendet.")
                return
            if not k:
                self.kopf.config(text="Noch kein Gleismagnet erkannt", fg=DIM)
                self.werte.config(text="Erkennung über die PZB-Leuchtmelder, die Beeinflussungs"
                                       "meldungen von Zusi oder die PZB-Hupe. Fehlen alle PZB-"
                                       "Daten (ETCS mit PZB als STM), werden die Magnete aus den "
                                       "Signaldaten geschätzt.")
                return
            zu_schnell = k["warn"]
            if k["laufend"]:
                self.kopf.config(text=("⚠ ZU SCHNELL – sofort bremsen!  " if zu_schnell else "")
                                 + k["text"], fg=ROT if zu_schnell else GELB)
                rest = f"noch {meter(k['rest_m'])}"
                if k["art"] == "punkt":
                    if k["rest_t"]:
                        rest = f"Prüfung in {k['rest_t']:.0f} s"
                    elif k["v_ue"] is None:
                        rest = "Prüfung erfolgt – keine Überwachung mehr"
                    v_txt = (f"Prüfgeschwindigkeit {k['v_ue']:5.0f} km/h" if k["v_ue"] is not None
                             else "Prüfgeschwindigkeit   –  ")
                    prognose = ("\nPrüfpunkt voraus: Prognose bei gleichbleibender Geschwindigkeit"
                                if k["typ"] == "1000" and k["rest_t"] else "")
                else:
                    if k["rest_t"] is not None and k["rest_t"] > 0:
                        rest += f" / Rampe noch {k['rest_t']:.0f} s"
                    v_txt = f"V-Überwachung {k['v_ue']:5.0f} km/h"
                    prognose = ("\nKurve voraus: Prognose bei gleichbleibender Geschwindigkeit"
                                if k["typ"] == "1000" and k["rest_t"] else "")
                quelle = f"\nErkannt über: {k['quelle']}" if k.get("quelle") else ""
                self.werte.config(text=f"Ist {k['v']:5.0f} km/h   {v_txt}"
                                       f"   Ziel {k['v_ende']:.0f} km/h   {rest}{prognose}{quelle}")
            else:
                self.kopf.config(text=f"Beendet: {k['text']}", fg=DIM)
                self.werte.config(text=k["ende_grund"] + f"  (Grafik wird in "
                                       f"{KURVE_NACHLAUF_S:.0f} s ausgeblendet)")
            self._zeichnen(k)

        def _zeichnen(self, k):
            c = self.cv
            W = max(c.winfo_width(), 300)
            H = self.H
            l, r_, o, u = 44, 12, 10, 26
            vmax = max(k["v_start"] + 15, max((v for _, v in k["ist"]), default=0) + 10)
            L = k["laenge"]
            X = lambda s: l + (W - l - r_) * min(max(s, 0), L) / L
            Y = lambda v: o + (H - o - u) * (1 - min(max(v, 0), vmax) / vmax)
            # Raster
            schritt_v = 20 if vmax <= 200 else 40
            for v in range(0, int(vmax) + 1, schritt_v):
                c.create_line(l, Y(v), W - r_, Y(v), fill="#21262d")
                c.create_text(l - 6, Y(v), text=str(v), fill=DIM, anchor="e", font=("Segoe UI", 8))
            schritt_s = 250 if L > 500 else 50
            for s in range(0, int(L) + 1, schritt_s):
                c.create_line(X(s), o, X(s), H - u, fill="#21262d")
                c.create_text(X(s), H - u + 10, text=f"{s} m", fill=DIM, font=("Segoe UI", 8))
            if k["befreien"]:                        # ab hier Befreiung möglich
                xb = X(k["befreien"])
                c.create_line(xb, o, xb, H - u, fill="#6e7681", dash=(4, 3))
                c.create_text(xb + 3, o + 24, text=f"{k['befreien']:.0f} m", fill=DIM,
                              anchor="w", font=("Segoe UI", 8))
            # Zielgeschwindigkeit
            c.create_line(l, Y(k["v_ende"]), W - r_, Y(k["v_ende"]), fill=GRUEN, dash=(6, 4))
            # Überwachungskurve (rot) und Empfehlung 5 km/h darunter (gelb gestrichelt)
            pts = [p for s, v in k["kurve"] for p in (X(s), Y(v))]
            if len(pts) >= 4:
                c.create_line(*[p for s, v in k["kurve"] for p in (X(s), Y(max(v - 5, 0)))],
                              fill=GELB, dash=(3, 3), width=1)
                c.create_line(*pts, fill=ROT, width=2)
            # Punktprüfungen (I 54 / I 60): roter Prüfbalken am Prüfort
            for s_p, v_p, txt_p in k["punkte"]:
                xp = X(s_p)
                c.create_line(xp, Y(v_p), xp, H - u, fill=ROT, dash=(4, 3))
                c.create_line(xp - 14, Y(v_p), xp + 14, Y(v_p), fill=ROT, width=4)
                c.create_text(min(xp + 18, W - r_ - 90), Y(v_p) - 10,
                              text=f"{txt_p}: ≤ {v_p} km/h", fill=ROT, anchor="w",
                              font=("Segoe UI", 8, "bold"))
            # Ist-Verlauf (weiß) und aktuelle Position
            ist = [p for s, v in k["ist"][::max(1, len(k["ist"]) // 400)] for p in (X(s), Y(v))]
            if len(ist) >= 4:
                c.create_line(*ist, fill="#ffffff", width=2)
            x, y = X(k["s"]), Y(k["v"])
            farbe = ROT if k["warn"] else "#ffffff"
            c.create_oval(x - 5, y - 5, x + 5, y + 5, fill=farbe, outline="#000")
            # Legende
            breiten = (("Überwachung", ROT, 105), ("Empfehlung −5 km/h", GELB, 140),
                       ("Ist", "#ffffff", 50), ("Ziel", GRUEN, 50))
            xx = W - r_ - sum(b for _, _, b in breiten)
            for txt, col, b in breiten:
                c.create_line(xx, o + 6, xx + 16, o + 6, fill=col, width=2)
                c.create_text(xx + 20, o + 6, text=txt, fill=DIM, anchor="w", font=("Segoe UI", 8))
                xx += b

    class ScrollFrame(tk.Frame):
        """Rahmen mit senkrechter Scrollleiste und Mausrad."""

        def __init__(self, master):
            super().__init__(master, bg=BG)
            self.canvas = tk.Canvas(self, bg=BG, highlightthickness=0)
            self.sb = ttk.Scrollbar(self, orient="vertical", command=self.canvas.yview)
            self.canvas.configure(yscrollcommand=self.sb.set)
            self.sb.pack(side="right", fill="y")
            self.canvas.pack(side="left", fill="both", expand=True)
            self.inner = tk.Frame(self.canvas, bg=BG, padx=12)
            self._win = self.canvas.create_window((0, 0), window=self.inner, anchor="nw")
            self.inner.bind("<Configure>", lambda e: self.canvas.configure(
                scrollregion=self.canvas.bbox("all")))
            self.canvas.bind("<Configure>", lambda e: self.canvas.itemconfigure(
                self._win, width=e.width))
            self.bind_all("<MouseWheel>", self._rad)                     # Windows / macOS
            self.bind_all("<Button-4>", lambda e: self.canvas.yview_scroll(-3, "units"))
            self.bind_all("<Button-5>", lambda e: self.canvas.yview_scroll(3, "units"))

        def _rad(self, e):
            if str(e.widget).startswith(str(self.canvas)) or e.widget == self.canvas:
                self.canvas.yview_scroll(int(-e.delta / 120) or (-1 if e.delta > 0 else 1),
                                         "units")

    class App(tk.Tk):
        def __init__(self):
            super().__init__()
            self.title("Zusi 3 – Geschwindigkeitsanzeige")
            self.configure(bg=BG)
            self.geometry("640x900")
            self.minsize(560, 400)
            self.konfig = Konfig()
            self.q = queue.Queue()
            self.client = None
            self.z = Zustand(self.konfig)
            self.dirty = False
            self.diag_win = None

            # ---- Verbindungsleiste (fest, scrollt nicht) ----
            top = tk.Frame(self, bg=BG, padx=12, pady=8)
            top.pack(fill="x")
            tk.Label(top, text="Host", bg=BG, fg=FG).pack(side="left")
            self.host = tk.StringVar(value=self.konfig["host"])
            tk.Entry(top, textvariable=self.host, width=14).pack(side="left", padx=4)
            tk.Label(top, text="Port", bg=BG, fg=FG).pack(side="left")
            self.port = tk.StringVar(value=str(self.konfig["port"]))
            tk.Entry(top, textvariable=self.port, width=6).pack(side="left", padx=4)
            self.btn = ttk.Button(top, text="Verbinden", command=self.toggle)
            self.btn.pack(side="left", padx=6)
            ttk.Button(top, text="Diagnose", command=self.show_diag).pack(side="right")
            ttk.Button(top, text="La importieren …", command=self.la_importieren).pack(side="right", padx=6)

            opt = tk.Frame(self, bg=BG, padx=12)
            opt.pack(fill="x")
            tk.Label(opt, text="Gleis:", bg=BG, fg=FG).pack(side="left")
            gw = self.konfig.get("gleis", "Automatisch")
            self.gleis_var = tk.StringVar(value=gw if gw in GLEIS_AUSWAHL else "Automatisch")
            cbg = ttk.Combobox(opt, textvariable=self.gleis_var, values=GLEIS_AUSWAHL,
                               state="readonly", width=12)
            cbg.pack(side="left", padx=(4, 16))
            cbg.bind("<<ComboboxSelected>>",
                     lambda e: self._opt("gleis", self.gleis_var.get()))
            self.la = tk.BooleanVar(value=self.konfig["la_beachten"])
            self.la_d = tk.BooleanVar(value=self.konfig.get("la_datei", True))
            self.sp_var = tk.BooleanVar(value=self.konfig.get("pzb_startprog", True))
            for text, var, key in (("Langsamfahrstellen aus Streckenwert erkennen",
                                    self.la, "la_beachten"),
                                   ("La ankündigen (zusi_la.csv)", self.la_d, "la_datei"),
                                   ("PZB-Startprogramm", self.sp_var, "pzb_startprog")):
                tk.Checkbutton(opt, text=text, variable=var, bg=BG, fg=FG, selectcolor=PANEL,
                               activebackground=BG, activeforeground=FG,
                               command=lambda v=var, k=key: self._opt(k, v.get())
                               ).pack(side="left", padx=(0, 12))

            opt2 = tk.Frame(self, bg=BG, padx=12)
            opt2.pack(fill="x", pady=(2, 0))
            tk.Label(opt2, text="PZB-Bremskurven:", bg=BG, fg=FG).pack(side="left")
            wahl = self.konfig.get("pzb_system", "Automatisch")
            self.pzb_sys = tk.StringVar(value=wahl if wahl in PZB_SYSTEM_AUSWAHL else "Automatisch")
            cb = ttk.Combobox(opt2, textvariable=self.pzb_sys, values=PZB_SYSTEM_AUSWAHL,
                              state="readonly", width=16)
            cb.pack(side="left", padx=4)
            cb.bind("<<ComboboxSelected>>",
                    lambda e: self._opt("pzb_system", self.pzb_sys.get()))
            self.pzb_sys_lbl = tk.Label(opt2, text="", bg=BG, fg=DIM, font=("Segoe UI", 9))
            self.pzb_sys_lbl.pack(side="left", padx=6)
            tk.Label(opt2, text="Magnete schätzen:", bg=BG, fg=FG).pack(side="right")
            sw = self.konfig.get("pzb_schaetzen", "Automatisch")
            self.pzb_sch = tk.StringVar(value=sw if sw in PZB_SCHAETZEN_AUSWAHL else "Automatisch")
            cbs = ttk.Combobox(opt2, textvariable=self.pzb_sch, values=PZB_SCHAETZEN_AUSWAHL,
                               state="readonly", width=11)
            cbs.pack(side="right", padx=4, before=None)
            cbs.bind("<<ComboboxSelected>>",
                     lambda e: self._opt("pzb_schaetzen", self.pzb_sch.get()))

            opt3 = tk.Frame(self, bg=BG, padx=12)
            opt3.pack(fill="x", pady=(2, 0))
            self.gleis_lbl = tk.Label(opt3, text="", bg=BG, fg=DIM, font=("Segoe UI", 9))
            self.gleis_lbl.pack(side="left")
            self.la_lbl = tk.Label(opt3, text="", bg=BG, fg=DIM, font=("Segoe UI", 9))
            self.la_lbl.pack(side="left", padx=(16, 0))

            # ---- scrollbarer Anzeigebereich ----
            sf = ScrollFrame(self)
            sf.pack(fill="both", expand=True)
            body = sf.inner

            # Zeile: Streckenkilometer + Zusi-Uhr
            row0 = tk.Frame(body, bg=BG)
            row0.pack(fill="x", pady=(4, 0))
            row0.columnconfigure(0, weight=1, uniform="b")
            row0.columnconfigure(1, weight=1, uniform="b")
            pk = Panel(row0, "Streckenkilometer")
            pk.grid(row=0, column=0, sticky="nsew", padx=(0, 4))
            self.km_lbl = tk.Label(pk, text="–", bg=PANEL, fg=FG,
                                   font=("Consolas", 30, "bold"), anchor="w")
            self.km_lbl.pack(anchor="w")
            pu = Panel(row0, "Zusi-Zeit")
            pu.grid(row=0, column=1, sticky="nsew", padx=(4, 0))
            self.uhr_lbl = tk.Label(pu, text="--:--:--", bg="#000000", fg="#ff3b30",
                                    font=("Consolas", 30, "bold"), padx=10)
            self.uhr_lbl.pack(anchor="w")
            self.datum_lbl = tk.Label(pu, text="", bg=PANEL, fg=DIM, font=("Segoe UI", 10))
            self.datum_lbl.pack(anchor="w")

            row = tk.Frame(body, bg=BG)
            row.pack(fill="x")
            row.columnconfigure(0, weight=1, uniform="a")
            row.columnconfigure(1, weight=1, uniform="a")
            self.p_ist = SpeedPanel(row, "Gefahrene Geschwindigkeit", "#ffffff")
            self.p_ist.grid(row=0, column=0, sticky="nsew", padx=(0, 4), pady=4)
            self.p_erl = SpeedPanel(row, "Erlaubte Geschwindigkeit", BLAU)
            self.p_erl.grid(row=0, column=1, sticky="nsew", padx=(4, 0), pady=4)

            self.p_zb = Panel(body, "Zugbeeinflussung / Zustand")
            self.p_zb.pack(fill="x", pady=4)
            self.zb_warn = tk.Label(self.p_zb, text="", bg=PANEL, fg=ROT, wraplength=560,
                                    font=("Segoe UI", 14, "bold"), anchor="w", justify="left")
            self.zb_warn.pack(fill="x")
            self.zb_text = tk.Label(self.p_zb, text="–", bg=PANEL, fg=FG,
                                    font=("Segoe UI", 11), justify="left", anchor="w")
            self.zb_text.pack(fill="x")

            self.p_kurve = KurvenPanel(body)
            self.p_kurve.pack(fill="x", pady=4)

            self.p_next = CountdownPanel(body, "Nächste Geschwindigkeit (Vorschau 2 km)",
                                         VORSCHAU_SPEED_M, GELB)
            self.p_next.pack(fill="x", pady=4)
            self.p_halt = CountdownPanel(body, "Nächster Halt (Vorschau 3 km)",
                                         VORSCHAU_HALT_M, GRUEN)
            self.p_halt.pack(fill="x", pady=4)
            self.p_sig = SignalPanel(body, self._stil_geaendert, self.konfig["stil"])
            self.p_sig.pack(fill="x", pady=(4, 12))

            self.status = tk.Label(self, text="Nicht verbunden", bg=BG, fg=DIM,
                                   anchor="w", padx=12, pady=6)
            self.status.pack(fill="x", side="bottom")

            self.protocol("WM_DELETE_WINDOW", self.on_close)
            self.after(50, self.poll)
            self._blink_phase = True
            self.after(500, self._blink)
            self.redraw()

        # --- Einstellungen ------------------------------------------------
        def _opt(self, key, val):
            self.konfig[key] = val
            self.konfig.speichern()
            self.dirty = True

        def _stil_geaendert(self):
            self._opt("stil", self.p_sig.stil.get())

        def _blink(self):
            self._blink_phase = not self._blink_phase
            self.p_sig.blink(self._blink_phase)
            self.after(500, self._blink)

        # --- Verbindung -----------------------------------------------------
        def toggle(self):
            if self.client:
                self.client.stop()
                self.client = None
                self.btn.config(text="Verbinden")
                self.set_status("Nicht verbunden", DIM)
                self.z.reset()
                self.redraw()
                return
            try:
                port = int(self.port.get())
            except ValueError:
                self.set_status("Ungültiger Port", ROT)
                return
            self.konfig["host"], self.konfig["port"] = self.host.get().strip(), port
            self.konfig.speichern()
            self.client = ZusiClient(self.konfig["host"], port, self.q)
            self.client.start()
            self.btn.config(text="Trennen")

        def on_close(self):
            if self.client:
                self.client.stop()
            self.konfig.speichern()
            self.destroy()

        def set_status(self, text, color):
            c = {"green": GRUEN, "red": ROT, "orange": ORANGE}.get(color, color)
            self.status.config(text=text, fg=c)
            log = self.__dict__.setdefault("_statuslog", [])
            if not log or log[-1][1] != text:
                log.append((time.strftime("%H:%M:%S"), text))
                del log[:-30]

        def _vor_reset(self):
            """Diagnose der letzten Verbindung aufheben, bevor alles gelöscht wird."""
            if self.z.gesamtweg is not None or self.z.zb_raw is not None:
                try:
                    self.letzte_diag = (time.strftime("%H:%M:%S"), self.z.diagnose_text())
                except Exception:  # noqa: BLE001
                    pass

        def diagnose_gesamt(self):
            text = self.z.diagnose_text()
            log = self.__dict__.get("_statuslog") or []
            text += "\n--- Verbindung (letzte Statusmeldungen) ---\n" + (
                "\n".join(f"{t}  {m}" for t, m in log) or "(keine)") + "\n"
            ld = self.__dict__.get("letzte_diag")
            if ld and self.z.gesamtweg is None:
                text += (f"\n=== Letzte Verbindung vor der Trennung (gesichert {ld[0]}) ===\n"
                         + ld[1])
            return text

        def poll(self):
            try:
                while True:
                    msg = self.q.get_nowait()
                    kind = msg[0]
                    if kind == "status":
                        self.set_status(msg[1], msg[2])
                    elif kind == "reset":
                        self._vor_reset()
                        self.z.reset()
                    elif kind == "connected":
                        self._vor_reset()
                        self.z.reset()
                        self.z.connected_at = msg[1]
                    elif kind == "bed_angefordert":
                        self.z.bed_angefordert = msg[1]
                    elif kind == "ftd":
                        self.z.update_ftd(msg[1])
                    elif kind == "prog":
                        self.z.update_prog(msg[1])
                    elif kind == "bed":
                        self.z.update_bedienung(msg[1])
                    self.dirty = True
            except queue.Empty:
                pass
            if self.dirty:
                self.dirty = False
                self.redraw()
            self.after(50, self.poll)

        # --- Anzeige ----------------------------------------------------------
        def redraw(self):
            r = self.z.auswerten()
            v_ist, v_erl = r["v_ist"], r["v_erlaubt"]

            self.km_lbl.config(text=f"km {r['km']:.3f}".replace(".", ",")
                               if r["km"] is not None else "–")
            self.uhr_lbl.config(text=r["uhr"] or "--:--:--")
            self.datum_lbl.config(text=r["datum"])
            sys_name, herkunft = self.z.pzb_system()
            self.pzb_sys_lbl.config(text=f"aktiv: {sys_name} – {herkunft}")
            g = r.get("gleis")
            self.gleis_lbl.config(text=f"Gleis: {g}" if g else "",
                                  fg=ORANGE if g and g.startswith("Gegengleis") else DIM)
            ld = self.z.la_datei
            if ld.fehler:
                la_t = "La: Datei nicht lesbar"
            elif not ld.eintraege:
                la_t = "La: keine La-Datei – „La importieren …“"
            elif self.z.fpl is None:
                la_t = f"La: {len(ld.eintraege)} Einträge"
            else:
                la_t = f"La: {len(self.z.la_items)} auf diesem Fahrplan ({len(ld.eintraege)} in Datei)"
            self.la_lbl.config(text=la_t)

            rang = "\n".join(f"{n}: {w if w is not None else '–'}" for n, w in r["rang"])
            if v_erl is None:
                self.p_erl.set("–", sub=rang)
            else:
                self.p_erl.set(f"{v_erl:.0f}", ROT if v_erl < 0.5 else None,
                               sub=f"maßgebend: {r['quelle']}\n{rang}")

            if v_ist is None:
                self.p_ist.set("–")
            else:
                col = None
                if v_erl is not None:
                    if v_ist > v_erl + 5:
                        col = ROT
                    elif v_ist > v_erl + 0.5:
                        col = ORANGE
                self.p_ist.set(f"{v_ist:.0f}", col)

            warn = list(r["warnung"])
            self.zb_warn.config(text="\n".join(warn))
            info = list(r["info"])
            if r["la"]:
                info.append("⚠ " + r["la"])
            self.zb_text.config(text="\n".join(info) or "keine Daten")

            self.p_kurve.set(r["kurve"], r["magnete"], r["pzb_daten"])

            vs = r["vorschau"]
            if vs:
                d, v, src = vs[0]
                weitere = "\n".join(f"   {vv:.0f} km/h in {meter(dd)} ({s})"
                                    for dd, vv, s in vs[1:4])
                col = ROT if v < 0.5 else GELB
                self.p_next.set(f"{v:.0f} km/h", d,
                                f"Quelle: {src}" + (f"\nDanach:\n{weitere}" if weitere else ""),
                                col)
            else:
                sub = "Keine Geschwindigkeitsänderung in den nächsten 2 km"
                if r.get("fpl_naechste"):
                    dd, vv = r["fpl_naechste"]
                    sub += f"\n(laut Buchfahrplan: {vv:.0f} km/h in {meter(dd)})"
                elif self.z.fpl is None:
                    sub += "\n(kein Buchfahrplan empfangen)"
                self.p_next.set("—", None, sub)

            h = r["halt"]
            if h:
                d, name, ank, abf = h
                zeiten = "  ".join(x for x in (f"an {ank}" if ank else "",
                                               f"ab {abf}" if abf else "") if x)
                if d <= 10 and (v_ist or 0) < 1:
                    self.p_halt.set(name, 0, f"Halt erreicht  {zeiten}")
                else:
                    self.p_halt.set(name, d, zeiten)
            else:
                if self.z.fpl is None:
                    sub = self.z.fpl_fehler or "kein Buchfahrplan empfangen"
                elif r["halt_weiter"]:
                    d, name, ank, _ = r["halt_weiter"]
                    sub = (f"nächster Halt: {name} in {d / 1000:.1f} km"
                           + (f" (an {ank})" if ank else ""))
                else:
                    sub = "kein weiterer Halt im Buchfahrplan"
                self.p_halt.set("Kein Halt in den nächsten 3 km", None, sub, DIM)

            sp, ds = r["signal"]
            v_str = self.z.v_strecke * MS if self.z.v_strecke else None
            self.p_sig.set(sp, ds, v_str)
            if self.z.sig_raw is None:
                hinweis = "Zusi sendet keine Signaldaten (Status Signale)."
            elif self.z.sig.pfad_dist() is None:
                hinweis = "Signaldaten werden erkannt – bitte ein Stück fahren …"
            elif self.z.sig.pfad_speed() is None:
                hinweis = "Entfernung erkannt, Signalgeschwindigkeit noch nicht."
            else:
                hinweis = ""
            self.p_sig.hinweis.config(text=hinweis)

            zug = (self.z.fpl.zug if self.z.fpl else None) or self.z.zugnummer
            title = "Zusi 3 – Geschwindigkeitsanzeige"
            self.title(f"{title} – {zug}" if zug else title)

            if self.diag_win and self.diag_win.winfo_exists():
                self._diag_fuellen()

        # --- Diagnose ---------------------------------------------------------
        def la_importieren(self):
            from tkinter import filedialog, messagebox
            pfad = filedialog.askopenfilename(
                parent=self, title="La-Heft (PDF) importieren",
                filetypes=[("La-Heft (PDF)", "*.pdf"), ("Alle Dateien", "*.*")])
            if not pfad:
                return
            try:
                with open(pfad, "rb") as f:
                    daten = f.read()
                b = self.z.la_datei.importieren(daten)
            except Exception as e:  # noqa: BLE001
                messagebox.showerror("La importieren", f"Die PDF konnte nicht gelesen werden:\n{e}", parent=self)
                return
            self.z.la_neu_zuordnen()
            def kurz(e):
                v = f"{e['v_kmh']} km/h" if e.get("v_kmh") else (e.get("Besonderheit") or e.get("Gruende") or "")[:30]
                return f"  Nr {e.get('Nr', '')} · {e.get('Strecke', '')} · km {e.get('km_von', '')}–{e.get('km_bis', '')} · {v}"
            zeilen = [f"Ausgabe: {b['ausgabe'] or 'unbekannt'}",
                      f"Gelesene Einträge: {b['gelesen']}",
                      f"Neu hinzugefügt: {len(b['neu'])}",
                      f"Fehlende Angaben ergänzt: {len(b['ergaenzt'])}",
                      f"Schon vorhanden: {b['gleich']}"]
            if b["neu"]:
                zeilen += ["", "Neu:"] + [kurz(e) for e in b["neu"][:12]]
                if len(b["neu"]) > 12:
                    zeilen.append(f"  … und {len(b['neu']) - 12} weitere")
            if b["nicht_mehr"]:
                zeilen += ["", f"{len(b['nicht_mehr'])} Einträge der La-Datei stehen nicht in dieser PDF.",
                           "Sie bleiben erhalten; zum Abschalten in zusi_la.csv bei „Aktiv“ 0 eintragen."]
            zeilen += ["", f"Gespeichert in:\n{self.z.la_datei.pfad}"]
            messagebox.showinfo("La importiert", "\n".join(zeilen), parent=self)
            self.dirty = True

        def show_diag(self):
            if self.diag_win and self.diag_win.winfo_exists():
                self.diag_win.lift()
                return
            w = self.diag_win = tk.Toplevel(self)
            w.title("Diagnose – Signaldaten zuordnen")
            w.geometry("820x640")
            leiste = tk.Frame(w, padx=8, pady=6)
            leiste.pack(fill="x")
            self.diag_vars = {}
            for key, text in (("signal_speed", "Signalgeschwindigkeit:"),
                              ("signal_dist", "Entfernung zum Signal:")):
                tk.Label(leiste, text=text).pack(side="left")
                var = tk.StringVar(value=self.konfig.get(key, "Automatisch"))
                cb = ttk.Combobox(leiste, textvariable=var, width=22)
                cb.pack(side="left", padx=(4, 14))
                var.trace_add("write", lambda *_, k=key, v=var: self._opt(k, v.get()))
                self.diag_vars[key] = cb
            ttk.Button(leiste, text="Diagnose speichern …",
                       command=self._diag_speichern).pack(side="right")
            self.diag_text = tk.Text(w, font=("Consolas", 9), wrap="none")
            ys = ttk.Scrollbar(w, orient="vertical", command=self.diag_text.yview)
            self.diag_text.configure(yscrollcommand=ys.set)
            ys.pack(side="right", fill="y")
            self.diag_text.pack(fill="both", expand=True)
            self._diag_fuellen()

        def _diag_fuellen(self):
            pfade = ["Automatisch"] + [p for p in sorted(self.z.sig.werte)]
            for cb in self.diag_vars.values():
                cb.configure(values=pfade)
            pos = self.diag_text.yview()
            self.diag_text.delete("1.0", "end")
            text = self.diagnose_gesamt()
            self.diag_text.insert("1.0", text[:60000])
            self.diag_text.yview_moveto(pos[0])

        def _diag_speichern(self):
            from tkinter import filedialog, messagebox
            pfad = filedialog.asksaveasfilename(
                parent=self.diag_win, defaultextension=".txt",
                initialfile=f"zusi_tacho_diagnose_{time.strftime('%Y%m%d_%H%M%S')}.txt",
                filetypes=[("Textdatei", "*.txt")])
            if not pfad:
                return
            with open(pfad, "w", encoding="utf-8") as f:
                f.write(self.diagnose_gesamt())
            extra = []
            basis = pfad[:-4] if pfad.lower().endswith(".txt") else pfad
            for endung, raw in (("_la.xml", self.z.la_roh), ("_streckennummern.xml", self.z.strnr_roh)):
                if raw:
                    try:
                        with open(basis + endung, "wb") as f:
                            f.write(raw)
                        extra.append(basis + endung)
                    except OSError:
                        pass
            info = f"Diagnose gespeichert:\n{pfad}"
            if extra:
                info += "\n\nZusätzlich:\n" + "\n".join(extra)
            messagebox.showinfo("Gespeichert", info, parent=self.diag_win)



if __name__ == "__main__":
    if tk is None:
        raise SystemExit("tkinter ist nicht installiert.")
    App().mainloop()
