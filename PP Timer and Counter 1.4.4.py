import array
import base64
import csv
import ctypes
import datetime
import io
import json
import math
import os
import re
import struct
import sys
import tempfile
import threading
import time
import tkinter as tk
import wave
import zipfile
import zlib
from ctypes import wintypes
from tkinter import ttk, scrolledtext, filedialog, font as tkfont
from xml.sax.saxutils import escape

import pyperclip

# pyperclip sets up its Windows clipboard calls on the first paste or copy.
# That setup, and OpenClipboard itself, is not safe from two threads at once.
# Every clipboard call takes this lock. The watcher starts only after a paste
# on the window thread has finished the setup.
_clipboard_lock = threading.Lock()


def clipboard_paste():
    with _clipboard_lock:
        return pyperclip.paste()


def clipboard_copy(text):
    with _clipboard_lock:
        pyperclip.copy(text)


def clipboard_copy_then_paste(text):
    with _clipboard_lock:
        pyperclip.copy(text)
        return pyperclip.paste()


def prime_clipboard():
    try:
        clipboard_paste()
    except Exception:
        pass


try:
    import winreg
except ImportError:
    winreg = None

try:
    import winsound
except ImportError:
    winsound = None

POLL_SECONDS = 0.15
PASTE_ADVANCE_DELAY_MS = 100
COPY_SPLIT_BORDER = "#FF0000"
WH_KEYBOARD_LL = 13
WM_KEYDOWN = 0x0100
WM_KEYUP = 0x0101
WM_QUIT = 0x0012
VK_SHIFT = 0x10
VK_CONTROL = 0x11
VK_MENU = 0x12
VK_V = 0x56
PM_NOREMOVE = 0

_LRESULT = ctypes.c_ssize_t
_ULONG_PTR = ctypes.c_size_t


class _KBDLLHOOKSTRUCT(ctypes.Structure):
    _fields_ = (
        ("vkCode", wintypes.DWORD),
        ("scanCode", wintypes.DWORD),
        ("flags", wintypes.DWORD),
        ("time", wintypes.DWORD),
        ("dwExtraInfo", _ULONG_PTR),
    )


_LowLevelKeyboardProc = ctypes.WINFUNCTYPE(
    _LRESULT, ctypes.c_int, wintypes.WPARAM, wintypes.LPARAM
)

try:
    _user32 = ctypes.WinDLL("user32", use_last_error=True)
    _kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
    _user32.SetWindowsHookExW.restype = wintypes.HHOOK
    _user32.SetWindowsHookExW.argtypes = (
        ctypes.c_int,
        _LowLevelKeyboardProc,
        wintypes.HINSTANCE,
        wintypes.DWORD,
    )
    _user32.CallNextHookEx.restype = _LRESULT
    _user32.CallNextHookEx.argtypes = (
        wintypes.HHOOK,
        ctypes.c_int,
        wintypes.WPARAM,
        wintypes.LPARAM,
    )
    _user32.UnhookWindowsHookEx.restype = wintypes.BOOL
    _user32.UnhookWindowsHookEx.argtypes = (wintypes.HHOOK,)
    _user32.GetMessageW.restype = ctypes.c_int
    _user32.GetMessageW.argtypes = (
        ctypes.POINTER(wintypes.MSG),
        wintypes.HWND,
        wintypes.UINT,
        wintypes.UINT,
    )
    _user32.PeekMessageW.restype = wintypes.BOOL
    _user32.PeekMessageW.argtypes = (
        ctypes.POINTER(wintypes.MSG),
        wintypes.HWND,
        wintypes.UINT,
        wintypes.UINT,
        wintypes.UINT,
    )
    _user32.TranslateMessage.argtypes = (ctypes.POINTER(wintypes.MSG),)
    _user32.DispatchMessageW.argtypes = (ctypes.POINTER(wintypes.MSG),)
    _user32.PostThreadMessageW.restype = wintypes.BOOL
    _user32.PostThreadMessageW.argtypes = (
        wintypes.DWORD,
        wintypes.UINT,
        wintypes.WPARAM,
        wintypes.LPARAM,
    )
    _user32.GetAsyncKeyState.restype = wintypes.SHORT
    _user32.GetAsyncKeyState.argtypes = (ctypes.c_int,)
    _user32.GetAncestor.restype = wintypes.HWND
    _user32.GetAncestor.argtypes = (wintypes.HWND, wintypes.UINT)
    _user32.GetWindowRect.restype = wintypes.BOOL
    _user32.GetWindowRect.argtypes = (wintypes.HWND, ctypes.POINTER(wintypes.RECT))
    _user32.GetCursorPos.restype = wintypes.BOOL
    _user32.GetCursorPos.argtypes = (ctypes.POINTER(wintypes.POINT),)
    _user32.WindowFromPoint.restype = wintypes.HWND
    _user32.WindowFromPoint.argtypes = (wintypes.POINT,)
    _kernel32.GetCurrentThreadId.restype = wintypes.DWORD
except (AttributeError, OSError):
    _user32 = None
    _kernel32 = None

try:
    _dwmapi = ctypes.WinDLL("dwmapi", use_last_error=True)
    _dwmapi.DwmGetWindowAttribute.argtypes = (
        wintypes.HWND,
        wintypes.DWORD,
        ctypes.c_void_p,
        wintypes.DWORD,
    )
    _dwmapi.DwmGetWindowAttribute.restype = ctypes.c_long
except (AttributeError, OSError):
    _dwmapi = None
CHAT_POLL_SECONDS = 0.25
DUPLICATE_BLOCK_SECONDS = 120
PASTE_LIMIT = 240
SPLIT_AT = 230
FRAY_MARKER_GAP = "   "
COPY_SPLIT_CAP = 9
PAD = "\u00A0"
PAD_REPEAT = 1


def app_dir():
    if getattr(sys, "frozen", False):
        return os.path.dirname(os.path.abspath(sys.executable))
    return os.path.dirname(os.path.abspath(__file__))


def resource_path(name):
    if getattr(sys, "frozen", False):
        return os.path.join(sys._MEIPASS, name)
    return os.path.join(os.path.dirname(os.path.abspath(__file__)), name)


SETTINGS_FILE = os.path.join(
    app_dir(),
    "PP Timer and Counter Settings.txt",
)
PAST_RUNS_LIMIT = 10
PAST_RUNS_HEADER = "----------Past runs. Newest on top----------"
HISTORY_HEADER = "New runs go on the bottom."
HISTORY_FILE_STEM = "PP Timer and Counter History"
HISTORY_FILE_TYPES = ("txt", "tsv", "xlsx")
_HISTORY_DIVIDER_RE = re.compile(r"-{5,}\s+(\d+)\s+-{5,}")
STARTUP_REG_KEY = r"Software\Microsoft\Windows\CurrentVersion\Run"
STARTUP_REG_NAME = "PP Timer and Counter"



PETE_PAUSE_PREFIX = "the purser is checking a manifest. the heathens can wait"
PETE_RESUME_PREFIX = "manifest checked. back to it"

TIMER_MODES = ("ci", "lair", "ww")
TIMER_120_TRIGGER_PREFIX = "game over.  winner"


CI_RUMBLE_TRIGGER_PREFIX = "enlightened one says"
CI_RUMBLE_START_SECONDS = -13
CI_RUMBLE_TRIGGER_IGNORE_SECONDS = 2
YARR_STANDARD_PREFIX = "yarr! they really have it in fer us! ships may be sunk in this battle!"
BARON_HAUL_START = "the treasure drums be open! haul all ye can from the green an' gold drums while yer champions hold off the baron!"
BARON_HAUL_STOP = "the grizzled baron sends ye on yer way. every chest be yers!"
STANDARD_HOLD_SECONDS = 10
YOHOHO_RUMBLE_READY = "Reporting ready data.BoxingObject:"


def yohoho_rumble_ready(line):
    return YOHOHO_RUMBLE_READY in str(line or "")
CI_DETECT_PREFIX = (
    "ye land on the island, but an angry mob of its inhabitants stands between ye and yer rightful plunderin'!",
    "boarders from the raft clamber onto yer",
    "a cursed islander was driven off",
    "with the islanders subdued",
)

LAIR_DETECT_PREFIX = "welcome to the vampire sanctum"

WW_RUMBLE_OFFSET = 9
WW_SURVIVAL_BONUS_SECONDS = 180
WW_FORAGE_DISPLAY_EXTRA = 2
WW_UNKNOWN_TIME_LABEL = "?:??"
WW_RUMBLE_TRIGGER_PREFIX = "the more of ye survive, the longer ye'll have to forage!"
WW_STATIONS_RE = re.compile(r"^(\d+)\s+o'\s+(\d+)\s+still standin'!")
GATHER_TIMER_RE = re.compile(r"^the wolf-kin gather!\s+(\d+)\s+seconds!")
FLEE_TIMER_PREFIX = "the pack has overrun the crew! ye flee back to the ship."
CHART_ALL_PHRASE = "charting has turned back the last werewolf! the next wave be all wolf-kin."
CHART_LEFT_RE = re.compile(
    r"charting has turned back more o' the werewolves! only (\d+) left in the next wave"
)
WW_DETECT_PREFIX = (
    "hark the dread howlin'! 'tis woodhallow isle, realm o' the wolf-folk!",
    "wolf-kin approach!",
    "transformation!",
    WW_RUMBLE_TRIGGER_PREFIX,
)

RUMBLE_INSTA_SIZE = (
    "14 - 15",
    "10 - 13",
    "9 - 10",
    "7 - 9",
    "7 - 8",
    "6 - 7",
    "5 - 7",
    "5 - 6",
    "5 - 6",
    "4 - 5",
)

TIMER_BUTTON_CANCEL_SECONDS = 2
TIMER_HOLD_AT_MAX_SECONDS = 5
TIMER_MAX_SECONDS = 120
TIMER_LAIR_OFFSET = 2
TIMER_CI_OFFSET = 0

GAP_WINDOW_X = 7
GAP_WINDOW_TOP = 4
GAP_MODE_TO_TOGGLE = 8
GAP_SETTINGS_BELOW_MODE = 15
GAP_BUTTON_ROW_TOP = 22
GAP_BUTTON_BETWEEN = 6
GAP_BUTTON_STACK = 6
GAP_OPTIONS_TOP = 5
GAP_CHECK_BETWEEN = 4
GAP_UNDO_LEFT = 8
GAP_TAB_STRIP_TOP = 8
GAP_OUTPUT_TOP = 8
GAP_OUTPUT_BOTTOM = 8
GAP_OUTPUT_FRAME = 0

WINDOW_DEFAULT_W = 387
WINDOW_DEFAULT_H = 600
WINDOW_MIN_W = 206
WINDOW_MIN_H = 115

TAB_STRIP_HEIGHT = 28
TAB_PADX_NAMED = 4
TAB_PADX_NUMBERED = 4
TAB_PADY = 2
TAB_DIVIDER_WIDTH = 1
COPY_BUTTON_WIDTH = 175
WAITING_BOX_PADX = 4
WAITING_BOX_PADY = 2

DELETE_MENU_PADX = 10
DELETE_MENU_PADY = 4
DELETE_MENU_BORDER = 1

WARNING_TOOLTIP_PADX = 8
WARNING_TOOLTIP_PADY = 4
WARNING_TOOLTIP_WRAP = 180

IDENTICAL_BAR_COLOR = "#FF2A2A"
IDENTICAL_BAR_HEIGHT = 5
IDENTICAL_TIP_TEXT = "Identical tabs. Delete one if this was unintentional"

SETTINGS_PADX = 10
SETTINGS_GAP_TOP = 12
SETTINGS_GAP_LABEL = 4
SETTINGS_GAP_ROW = 6
SETTINGS_GAP_TIMER_ROW = 2
SETTINGS_TIMER_BUTTON_GAP = 4
SETTINGS_GAP_SAVE = 16
SETTINGS_LABEL_TO_TOGGLE = 10
SETTINGS_W = 476
SETTINGS_H = 740

TOKEN_COL_GAP = " "
DUTY_CARP_GAP = 1
DUTY_HAUL_GAP = 1
DUTY_FORAGE_GAP = 1
DEFAULT_DNAV_SCORES = (1, 2, 3)

TIMER_W = 195
TIMER_H = 103
TIMER_BUTTON_LEFT = 3
TIMER_BUTTON_TOP = 3
TIMER_BUTTON_BOTTOM = 3
CI_FORAGE_GAP = 4
FORAGE_120_W = 30
FORAGE_120_H = 30
FORAGE_RUMBLE_GAP = 3
PLANK_BUTTON_BORDER = 2
TIMER_X = -6
TIMER_Y = 4
GEAR_SIZE = 25
GEAR_MARGIN = 2
TIMER_ONLY_PAD = 8
TIMER_ONLY_PAD_TOP = 9
TIMER_FONT_SIZE = 48
TIMER_CENTER_X = 117
TIMER_CENTER_Y = 50
TIMER_NUMBER_LEFT = 4
RUMBLE_FONT_SIZE = 44
RUMBLE_COLON_PAD = 8
RUMBLE_DROP = 15
INSTA_SIZE_FONT_SIZE = 20
INSTA_SIZE_Y = 22
CHART_PERCENT_FONT_SIZE = 16
CHART_PERCENT_LIFT = 35
CHART_PERCENT_LEFT = 3
CHART_MOON_SPREAD = 20
WW_TOTAL_FONT_SIZE = 14
WW_TOTAL_Y = 90

TIMER_VIS_SHOW = "show"
TIMER_VIS_HIDE = "hide"
TIMER_VIS_HOVER = "hover"
TIMER_BG = "#999999"
PLANK_ORANGE = "#FF5000"
PLANK_TEXT_DX = 12
PLANK_SWABBIE_LIFT = 13
PLANK_TEXT = "Plank\nswabbie"
PLANK_HOLD_MS = 11000
PLANK_FLASHES = 3
PLANK_FLASH_SPAN_MS = 1500
SOUND_DNAV = "dnav"
SOUND_PLANK = "plank"
DNAV_DISPLAY_SHOW = "show + grey"
DNAV_DISPLAY_GREEN = "show + green"
DNAV_DISPLAY_HIDE = "hide"
DNAV_GREEN = "#60B35E"
TIMER_LOW_RED = "#B45C5C"
TIMER_LOW_MAX_SECONDS = 20
# Consolas bold digits fill about this much of the point size. The font line is taller.
TIMER_DIGIT_INK_RATIO = 43 / 48
TIMER_LOW_BAND_PAD_X = 10
TIMER_LOW_BAND_PAD_Y = 9

PAUSE_SCRIM_ALPHA = 105
PAUSE_SYMBOL_RGBA = (176, 176, 176, 175)
PAUSE_BAR_WIDTH = 16
PAUSE_BAR_HEIGHT = 54
PAUSE_BAR_GAP = 18

COLUMN_KEYS = ("brackets", "avg", "cc", "number", "name")
COLUMN_LABELS = {
    "brackets": "[1,2,3]",
    "avg": "Avg",
    "cc": "(CC)",
    "number": "1",
    "name": "Name",
}
DEFAULT_COLUMN_ORDER = ["number", "name", "brackets", "avg", "cc"]
CHECKBOX_COLUMN_KEYS = ("brackets", "avg", "cc")
TEXT_WIDGETS = ("Entry", "TEntry", "Text")

TEXT_SPACING_PP = "puzzle_pirates"
TEXT_SPACING_NOTEPAD = "notepad"
TEXT_SPACING_NONE = "none"
TEXT_STYLE_NOTEPAD = "notepad"
TEXT_STYLE_PP = "puzzle_pirates"

NAMES_ALIGN_LEFT = "left"
NAMES_ALIGN_RIGHT = "right"

OCEANS = ("Emerald", "Cerulean", "Meridian", "Opal", "Jade")

SHEET_FORMAT_NUMBER = "number"
SHEET_FORMAT_BOTH = "both"

SHEET_SECTION_ORDER = ("carpentry", "haul", "navigation", "harvesting")
SHEET_SECTION_LABELS = {
    "harvesting": "forage",
    "navigation": "Dnav",
    "haul": "TH",
    "carpentry": "carp",
}

CHAR_UNITS = {
    "0": 6, "1": 6, "2": 6, "3": 6, "4": 6, "5": 6, "6": 6, "7": 6, "8": 6, "9": 6,
    " ": 3, "-": 3, ",": 3, "[": 3, "]": 3, ".": 3,
    "A": 6, "B": 6, "C": 6, "D": 6, "E": 7, "F": 6, "G": 8, "H": 7, "I": 3, "J": 5,
    "K": 7, "L": 6, "M": 9, "N": 7, "O": 8, "P": 7, "Q": 8, "R": 7, "S": 7, "T": 7,
    "U": 7, "V": 7, "W": 9, "X": 7, "Y": 7, "Z": 6,
    "a": 6, "b": 6, "c": 6, "d": 6, "e": 6, "f": 3, "g": 6, "h": 6, "i": 3, "j": 3,
    "k": 4, "l": 3, "m": 9, "n": 6, "o": 6, "p": 6, "q": 6, "r": 3, "s": 4, "t": 3,
    "u": 6, "v": 5, "w": 7, "x": 5, "y": 5, "z": 5,
}
DEFAULT_UNITS = 8
SPACE_UNITS = 3
CHAR_UNITS[PAD] = SPACE_UNITS

YPP_FONT_HEIGHT = 14
YPP_SPACE_WIDTH = 3
YPP_TAB_STOP = 48
YPP_LIST_FONT = ("Consolas", 9)
NOTEPAD_LIST_FONT = ("Consolas", 11)

YPP_GLYPHS = {
    'a': (6, (0x0, 0x0, 0x0, 0x0, 0x0, 0x1c, 0x10, 0x1c, 0x12, 0x1e, 0x0, 0x0, 0x0, 0x0)),
    'b': (6, (0x0, 0x0, 0x0, 0x2, 0x2, 0xe, 0x12, 0x12, 0x12, 0xe, 0x0, 0x0, 0x0, 0x0)),
    'c': (6, (0x0, 0x0, 0x0, 0x0, 0x0, 0xc, 0x12, 0x2, 0x12, 0xc, 0x0, 0x0, 0x0, 0x0)),
    'd': (6, (0x0, 0x0, 0x0, 0x10, 0x10, 0x1c, 0x12, 0x12, 0x12, 0x1c, 0x0, 0x0, 0x0, 0x0)),
    'e': (6, (0x0, 0x0, 0x0, 0x0, 0x0, 0xc, 0x12, 0x1e, 0x2, 0x1c, 0x0, 0x0, 0x0, 0x0)),
    'f': (3, (0x0, 0x0, 0x0, 0x4, 0x2, 0x7, 0x2, 0x2, 0x2, 0x2, 0x0, 0x0, 0x0, 0x0)),
    'g': (6, (0x0, 0x0, 0x0, 0x0, 0x0, 0x1c, 0x12, 0x12, 0x12, 0x1c, 0x12, 0xc, 0x0, 0x0)),
    'h': (6, (0x0, 0x0, 0x0, 0x2, 0x2, 0xe, 0x12, 0x12, 0x12, 0x12, 0x0, 0x0, 0x0, 0x0)),
    'i': (3, (0x0, 0x0, 0x0, 0x2, 0x0, 0x2, 0x2, 0x2, 0x2, 0x2, 0x0, 0x0, 0x0, 0x0)),
    'j': (3, (0x0, 0x0, 0x0, 0x2, 0x0, 0x2, 0x2, 0x2, 0x2, 0x2, 0x2, 0x1, 0x0, 0x0)),
    'k': (4, (0x0, 0x0, 0x0, 0x1, 0x1, 0x9, 0x5, 0x7, 0x5, 0x9, 0x0, 0x0, 0x0, 0x0)),
    'l': (3, (0x0, 0x0, 0x0, 0x2, 0x2, 0x2, 0x2, 0x2, 0x2, 0x2, 0x0, 0x0, 0x0, 0x0)),
    'm': (9, (0x0, 0x0, 0x0, 0x0, 0x0, 0x7e, 0x92, 0x92, 0x92, 0x92, 0x0, 0x0, 0x0, 0x0)),
    'n': (6, (0x0, 0x0, 0x0, 0x0, 0x0, 0xe, 0x12, 0x12, 0x12, 0x12, 0x0, 0x0, 0x0, 0x0)),
    'o': (6, (0x0, 0x0, 0x0, 0x0, 0x0, 0xc, 0x12, 0x12, 0x12, 0xc, 0x0, 0x0, 0x0, 0x0)),
    'p': (6, (0x0, 0x0, 0x0, 0x0, 0x0, 0xe, 0x12, 0x12, 0x12, 0xe, 0x2, 0x2, 0x0, 0x0)),
    'q': (6, (0x0, 0x0, 0x0, 0x0, 0x0, 0x1c, 0x12, 0x12, 0x12, 0x1c, 0x10, 0x10, 0x0, 0x0)),
    'r': (3, (0x0, 0x0, 0x0, 0x0, 0x0, 0x6, 0x2, 0x2, 0x2, 0x2, 0x0, 0x0, 0x0, 0x0)),
    's': (4, (0x0, 0x0, 0x0, 0x0, 0x0, 0xe, 0x1, 0x6, 0x8, 0x7, 0x0, 0x0, 0x0, 0x0)),
    't': (3, (0x0, 0x0, 0x0, 0x2, 0x2, 0x7, 0x2, 0x2, 0x2, 0x6, 0x0, 0x0, 0x0, 0x0)),
    'u': (6, (0x0, 0x0, 0x0, 0x0, 0x0, 0x12, 0x12, 0x12, 0x12, 0x1c, 0x0, 0x0, 0x0, 0x0)),
    'v': (5, (0x0, 0x0, 0x0, 0x0, 0x0, 0x11, 0xa, 0xa, 0xa, 0x4, 0x0, 0x0, 0x0, 0x0)),
    'w': (7, (0x0, 0x0, 0x0, 0x0, 0x0, 0x49, 0x55, 0x55, 0x55, 0x22, 0x0, 0x0, 0x0, 0x0)),
    'x': (5, (0x0, 0x0, 0x0, 0x0, 0x0, 0x11, 0xa, 0x4, 0xa, 0x11, 0x0, 0x0, 0x0, 0x0)),
    'y': (5, (0x0, 0x0, 0x0, 0x0, 0x0, 0x11, 0xa, 0xa, 0xa, 0x4, 0x4, 0x2, 0x0, 0x0)),
    'z': (5, (0x0, 0x0, 0x0, 0x0, 0x0, 0x1f, 0x8, 0x4, 0x2, 0x1f, 0x0, 0x0, 0x0, 0x0)),
    'A': (6, (0x0, 0x0, 0x0, 0x8, 0x14, 0x14, 0x22, 0x3e, 0x22, 0x1, 0x0, 0x0, 0x0, 0x0)),
    'B': (6, (0x0, 0x0, 0x0, 0x1e, 0x22, 0x22, 0x3e, 0x22, 0x22, 0x1e, 0x0, 0x0, 0x0, 0x0)),
    'C': (6, (0x0, 0x0, 0x0, 0x1c, 0x22, 0x2, 0x2, 0x2, 0x22, 0x1c, 0x0, 0x0, 0x0, 0x0)),
    'D': (6, (0x0, 0x0, 0x0, 0xe, 0x12, 0x22, 0x22, 0x22, 0x12, 0xe, 0x0, 0x0, 0x0, 0x0)),
    'E': (7, (0x0, 0x0, 0x0, 0x3e, 0x2, 0x2, 0x3e, 0x2, 0x2, 0x3e, 0x0, 0x0, 0x0, 0x0)),
    'F': (6, (0x0, 0x0, 0x0, 0x1e, 0x2, 0x2, 0xe, 0x2, 0x2, 0x2, 0x0, 0x0, 0x0, 0x0)),
    'G': (8, (0x0, 0x0, 0x0, 0x18, 0x24, 0x2, 0x72, 0x42, 0x24, 0x18, 0x0, 0x0, 0x0, 0x0)),
    'H': (7, (0x0, 0x0, 0x0, 0x22, 0x22, 0x22, 0x3e, 0x22, 0x22, 0x22, 0x0, 0x0, 0x0, 0x0)),
    'I': (3, (0x0, 0x0, 0x0, 0x2, 0x2, 0x2, 0x2, 0x2, 0x2, 0x2, 0x0, 0x0, 0x0, 0x0)),
    'J': (5, (0x0, 0x0, 0x0, 0x8, 0x8, 0x8, 0x8, 0x8, 0x9, 0x7, 0x0, 0x0, 0x0, 0x0)),
    'K': (7, (0x0, 0x0, 0x0, 0x42, 0x22, 0x12, 0xa, 0x16, 0x22, 0x42, 0x0, 0x0, 0x0, 0x0)),
    'L': (6, (0x0, 0x0, 0x0, 0x2, 0x2, 0x2, 0x2, 0x2, 0x2, 0x3e, 0x0, 0x0, 0x0, 0x0)),
    'M': (9, (0x0, 0x0, 0x0, 0x82, 0xc6, 0xc6, 0xaa, 0xaa, 0xaa, 0x92, 0x0, 0x0, 0x0, 0x0)),
    'N': (7, (0x0, 0x0, 0x0, 0x22, 0x26, 0x26, 0x2a, 0x32, 0x32, 0x22, 0x0, 0x0, 0x0, 0x0)),
    'O': (8, (0x0, 0x0, 0x0, 0x3c, 0x42, 0x42, 0x42, 0x42, 0x42, 0x3c, 0x0, 0x0, 0x0, 0x0)),
    'P': (7, (0x0, 0x0, 0x0, 0x1e, 0x22, 0x22, 0x1e, 0x2, 0x2, 0x2, 0x0, 0x0, 0x0, 0x0)),
    'Q': (8, (0x0, 0x0, 0x0, 0x3c, 0x42, 0x42, 0x42, 0x42, 0x32, 0x7c, 0x0, 0x0, 0x0, 0x0)),
    'R': (7, (0x0, 0x0, 0x0, 0x1e, 0x22, 0x22, 0x1e, 0x12, 0x22, 0x22, 0x0, 0x0, 0x0, 0x0)),
    'S': (7, (0x0, 0x0, 0x0, 0x1c, 0x22, 0x2, 0x1c, 0x20, 0x22, 0x1c, 0x0, 0x0, 0x0, 0x0)),
    'T': (7, (0x0, 0x0, 0x0, 0x3e, 0x8, 0x8, 0x8, 0x8, 0x8, 0x8, 0x0, 0x0, 0x0, 0x0)),
    'U': (7, (0x0, 0x0, 0x0, 0x22, 0x22, 0x22, 0x22, 0x22, 0x22, 0x1c, 0x0, 0x0, 0x0, 0x0)),
    'V': (7, (0x0, 0x0, 0x0, 0x41, 0x22, 0x22, 0x22, 0x14, 0x14, 0x18, 0x0, 0x0, 0x0, 0x0)),
    'W': (9, (0x0, 0x0, 0x0, 0x111, 0x129, 0xaa, 0xaa, 0xaa, 0xaa, 0x44, 0x0, 0x0, 0x0, 0x0)),
    'X': (7, (0x0, 0x0, 0x0, 0x22, 0x14, 0x8, 0x8, 0x14, 0x22, 0x41, 0x0, 0x0, 0x0, 0x0)),
    'Y': (7, (0x0, 0x0, 0x0, 0x41, 0x22, 0x14, 0x8, 0x8, 0x8, 0x8, 0x0, 0x0, 0x0, 0x0)),
    'Z': (6, (0x0, 0x0, 0x0, 0x3f, 0x10, 0x8, 0x4, 0x2, 0x1, 0x3f, 0x0, 0x0, 0x0, 0x0)),
    'æ': (9, (0x0, 0x0, 0x0, 0x0, 0x0, 0x6c, 0x92, 0xfc, 0x12, 0xee, 0x0, 0x0, 0x0, 0x0)),
    'ø': (6, (0x0, 0x0, 0x0, 0x0, 0x0, 0x1c, 0xa, 0x16, 0x14, 0xe, 0x0, 0x0, 0x0, 0x0)),
    'å': (6, (0x0, 0x1c, 0x14, 0x1c, 0x0, 0x1c, 0x10, 0x1c, 0x12, 0x1e, 0x0, 0x0, 0x0, 0x0)),
    'Æ': (10, (0x0, 0x0, 0x0, 0x1f8, 0x28, 0x24, 0x1e2, 0x3e, 0x21, 0x1e1, 0x0, 0x0, 0x0, 0x0)),
    'Ø': (8, (0x0, 0x0, 0x0, 0x7c, 0x22, 0x52, 0x4a, 0x4a, 0x24, 0x3e, 0x0, 0x0, 0x0, 0x0)),
    'Å': (7, (0x0, 0x1c, 0x14, 0x1c, 0x14, 0x14, 0x22, 0x3e, 0x22, 0x41, 0x0, 0x0, 0x0, 0x0)),
    '1': (6, (0x0, 0x0, 0x0, 0x8, 0xc, 0xa, 0x8, 0x8, 0x8, 0x8, 0x0, 0x0, 0x0, 0x0)),
    '2': (6, (0x0, 0x0, 0x0, 0xe, 0x11, 0x10, 0x8, 0x4, 0x2, 0x1f, 0x0, 0x0, 0x0, 0x0)),
    '3': (6, (0x0, 0x0, 0x0, 0xe, 0x11, 0x10, 0xc, 0x10, 0x11, 0xe, 0x0, 0x0, 0x0, 0x0)),
    '4': (6, (0x0, 0x0, 0x0, 0x18, 0x14, 0x12, 0x11, 0x3f, 0x10, 0x10, 0x0, 0x0, 0x0, 0x0)),
    '5': (6, (0x0, 0x0, 0x0, 0x1e, 0x2, 0xf, 0x11, 0x10, 0x11, 0xe, 0x0, 0x0, 0x0, 0x0)),
    '6': (6, (0x0, 0x0, 0x0, 0xe, 0x11, 0xf, 0x11, 0x11, 0x11, 0xe, 0x0, 0x0, 0x0, 0x0)),
    '7': (6, (0x0, 0x0, 0x0, 0x1f, 0x8, 0x8, 0x4, 0x4, 0x2, 0x2, 0x0, 0x0, 0x0, 0x0)),
    '8': (6, (0x0, 0x0, 0x0, 0xe, 0x11, 0x11, 0xe, 0x11, 0x11, 0xe, 0x0, 0x0, 0x0, 0x0)),
    '9': (6, (0x0, 0x0, 0x0, 0xe, 0x11, 0x11, 0x11, 0x1e, 0x11, 0xe, 0x0, 0x0, 0x0, 0x0)),
    '0': (6, (0x0, 0x0, 0x0, 0xe, 0x11, 0x11, 0x11, 0x11, 0x11, 0xe, 0x0, 0x0, 0x0, 0x0)),
    '.': (3, (0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x2, 0x0, 0x0, 0x0, 0x0)),
    '-': (3, (0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0)),
    ':': (3, (0x0, 0x0, 0x0, 0x0, 0x0, 0x2, 0x0, 0x0, 0x0, 0x2, 0x0, 0x0, 0x0, 0x0)),
    ',': (3, (0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x2, 0x2, 0x0, 0x0, 0x0)),
    '\'': (2, (0x0, 0x0, 0x0, 0x1, 0x1, 0x1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0)),
    '[': (3, (0x0, 0x0, 0x0, 0x6, 0x2, 0x2, 0x2, 0x2, 0x2, 0x2, 0x2, 0x6, 0x0, 0x0)),
    ']': (3, (0x0, 0x0, 0x0, 0x3, 0x2, 0x2, 0x2, 0x2, 0x2, 0x2, 0x2, 0x3, 0x0, 0x0)),
    '(': (3, (0x0, 0x0, 0x0, 0x4, 0x2, 0x1, 0x1, 0x1, 0x1, 0x1, 0x2, 0x4, 0x0, 0x0)),
    ')': (3, (0x0, 0x0, 0x0, 0x1, 0x2, 0x4, 0x4, 0x4, 0x4, 0x4, 0x2, 0x1, 0x0, 0x0)),
    '/': (3, (0x0, 0x0, 0x0, 0x4, 0x4, 0x2, 0x2, 0x2, 0x1, 0x1, 0x0, 0x0, 0x0, 0x0)),
}


for _ypp_char, (_ypp_width, _ypp_rows) in YPP_GLYPHS.items():
    CHAR_UNITS[_ypp_char] = _ypp_width
CHAR_UNITS[" "] = YPP_SPACE_WIDTH
CHAR_UNITS[PAD] = YPP_SPACE_WIDTH


def ypp_line_layout(text):
    spans = []
    x = 0
    for ch in str(text):
        start = x
        if ch == "\t":
            x = (x // YPP_TAB_STOP + 1) * YPP_TAB_STOP
        elif ch in (" ", PAD):
            x += YPP_SPACE_WIDTH
        else:
            glyph = YPP_GLYPHS.get(ch)
            x += glyph[0] if glyph is not None else CHAR_UNITS.get(ch, DEFAULT_UNITS)
        spans.append((start, x))
    return spans


def ypp_boundary(spans, px):
    if not spans or px <= spans[0][0]:
        return 0
    for index, (start, end) in enumerate(spans):
        if px < end:
            if px < start:
                return index
            return index + 1 if px >= (start + end) / 2 else index
    return len(spans)


def ypp_word_span(text, col):
    if not text:
        return 0, 0
    if col <= 0:
        index = 0
    elif col >= len(text):
        index = len(text) - 1
    elif not text[col].isspace():
        index = col
    elif not text[col - 1].isspace():
        index = col - 1
    else:
        index = col
    space = text[index].isspace()
    start = index
    while start > 0 and text[start - 1].isspace() == space:
        start -= 1
    end = index + 1
    while end < len(text) and text[end].isspace() == space:
        end += 1
    return start, end


def ypp_selected_text(lines, anchor, head):
    if not lines or anchor is None or head is None or anchor == head:
        return ""
    (line1, col1), (line2, col2) = (anchor, head) if anchor < head else (head, anchor)
    if line1 == line2:
        return lines[line1][col1:col2]
    parts = [lines[line1][col1:], "\n"]
    for line in lines[line1 + 1:line2]:
        parts.append(line)
        parts.append("\n")
    parts.append(lines[line2][:col2])
    return "".join(parts)


def ypp_line_image(text, fg, bg, select=None, sel_fg=None, sel_bg=None):
    spans = ypp_line_layout(text)
    width = spans[-1][1] if spans else 1
    width = max(width, 1)
    rows = [[bg] * width for _ in range(YPP_FONT_HEIGHT)]
    sel_start = sel_end = 0
    if select:
        sel_start, sel_end = select
        if sel_end < sel_start:
            sel_start, sel_end = sel_end, sel_start
    for index, ch in enumerate(str(text)):
        start, end = spans[index]
        chosen = bool(select) and sel_start <= index < sel_end
        paper = sel_bg if chosen else bg
        ink = sel_fg if chosen else fg
        for y in range(YPP_FONT_HEIGHT):
            row = rows[y]
            for col in range(start, min(end, width)):
                row[col] = paper
        glyph = YPP_GLYPHS.get(ch)
        if glyph is None:
            continue
        glyph_width, bit_rows = glyph
        for y, bits in enumerate(bit_rows):
            row = rows[y]
            col = 0
            while bits and col < glyph_width:
                if bits & 1 and start + col < width:
                    row[start + col] = ink
                bits >>= 1
                col += 1
    img = tk.PhotoImage(width=width, height=YPP_FONT_HEIGHT)
    img.put([" ".join("{" + color + "}" for color in row) for row in rows])
    return img



NAME_CONVERT_EMPTY_BELOW = 8
NAME_CONVERT_W = 360
NAME_CONVERT_H = 430
NAME_CONVERT_MIN_W = 320
NAME_CONVERT_MIN_H = 360
NAME_CONVERT_RESIZABLE = True
NAME_CONVERT_PAD_X = 12
NAME_CONVERT_CHECK_TOP = 10
NAME_CONVERT_CHECK_GAP = 2
NAME_CONVERT_CHECK_BOTTOM = 8
NAME_CONVERT_TABLE_BOTTOM = 10
NAME_CONVERT_HEADER_FONT = ("Tahoma", 8)
NAME_CONVERT_HEADER_LEFT = 6
NAME_CONVERT_HEADER_RIGHT = 18
NAME_CONVERT_LIST_H = 250
NAME_CONVERT_CELL_GAP = 4
NAME_CONVERT_BOX_PAD = 3
NAME_CONVERT_ROW_GAP = 1
NAME_CONVERT_CELL_PAD_Y = 2
NAME_CONVERT_CELL_BG = "#FFFFFF"
NAME_CONVERT_CELL_FG = "#000000"
NAME_CONVERT_CELL_BORDER = "#7A7A7A"
NAME_CONVERT_CELL_FOCUS = "#003C74"
NAME_CONVERT_CELL_FONT = ("Tahoma", 8)
NAME_CONVERT_ARROW = "→"
NAME_CONVERT_BUTTON_GAP = 18
NAME_CONVERT_BUTTON_BOTTOM = 12
NAME_CONVERT_BTN_WIDTH = 10
NAME_CONVERT_BTN_PADX = 8
NAME_CONVERT_BTN_PADY = 2

CHAT_TAIL_BYTES = 8192
CHAT_SETTINGS_POLL_MS = 1000
CHAT_LOG_SLOTS = 4
GAME_FOLDER_SLOTS = 2


def xp_dialog_button(parent, text, command):
    return tk.Button(
        parent,
        text=text,
        command=command,
        width=NAME_CONVERT_BTN_WIDTH,
        relief="raised",
        bd=2,
        padx=NAME_CONVERT_BTN_PADX,
        pady=NAME_CONVERT_BTN_PADY,
    )


def normalize_column_order(order):
    result = []
    if isinstance(order, (list, tuple)):
        for key in order:
            key = str(key).strip().lower()
            if key in COLUMN_KEYS and key not in result:
                result.append(key)
    for key in DEFAULT_COLUMN_ORDER:
        if key not in result:
            result.append(key)
    return result


def normalize_text_spacing(value):
    value = str(value or "").strip().lower().replace(" ", "_")
    if value in ("notepad", "mono", "monospace"):
        return TEXT_SPACING_NOTEPAD
    if value in ("none", "off", "no", "nopad", "no_padding"):
        return TEXT_SPACING_NONE
    return TEXT_SPACING_PP


def normalize_text_style(value):
    value = str(value or "").strip().lower().replace(" ", "_")
    if value in ("puzzle_pirates", "puzzlepirates", "pp", "ypp"):
        return TEXT_STYLE_PP
    return TEXT_STYLE_NOTEPAD


def spacing_for_text_style(style, spacing):
    style = normalize_text_style(style)
    spacing = normalize_text_spacing(spacing)
    if style == TEXT_STYLE_PP and spacing == TEXT_SPACING_NOTEPAD:
        return TEXT_SPACING_PP
    return spacing


def normalize_names_align(value):
    value = str(value or "").strip().lower()
    if value in ("right", "end"):
        return NAMES_ALIGN_RIGHT
    return NAMES_ALIGN_LEFT


def normalize_ocean(value):
    value = str(value or "").strip()
    for ocean in OCEANS:
        if value.lower() == ocean.lower():
            return ocean
    return "Emerald"


def normalize_sheet_format(value):
    value = str(value or "").strip().lower().replace(" ", "").replace("+", "").replace("[", "").replace("]", "")
    if value in ("number", "num", "score"):
        return SHEET_FORMAT_NUMBER
    return SHEET_FORMAT_BOTH


def normalize_timer_visibility(value):
    value = str(value or "").strip().lower().replace(" ", "_").replace("-", "_")
    if value in ("hide", "hidden", "off", "no"):
        return TIMER_VIS_HIDE
    if value in ("hover", "mouseover", "mouse_over", "mouse", "over"):
        return TIMER_VIS_HOVER
    return TIMER_VIS_SHOW


def chat_log_key(path):
    path = str(path or "").strip()
    if not path:
        return ""
    try:
        return os.path.normcase(os.path.abspath(path))
    except (OSError, ValueError):
        return os.path.normcase(path)


def normalize_chat_log_paths(value, legacy="", slot_count=CHAT_LOG_SLOTS):
    slots = [""] * slot_count
    raw = list(value) if isinstance(value, (list, tuple)) else []
    if not any(str(item or "").strip() for item in raw):
        legacy = str(legacy or "").strip()
        raw = [legacy] if legacy else []
    seen = set()
    for index, item in enumerate(raw[:slot_count]):
        path = str(item or "").strip()
        if not path:
            continue
        key = chat_log_key(path)
        if not key or key in seen:
            continue
        seen.add(key)
        slots[index] = path
    return slots


def normalize_game_folder_paths(value):
    return normalize_chat_log_paths(value, slot_count=GAME_FOLDER_SLOTS)


def is_yohoho_log_name(name):
    low = str(name).lower()
    return low.startswith("yohoho_") and low.endswith(".log")


def yohoho_log_paths(folders):
    found = []
    seen = set()
    for folder in folders:
        folder = str(folder or "").strip()
        if not folder or not os.path.isdir(folder):
            continue
        try:
            names = os.listdir(folder)
        except OSError:
            continue
        for name in sorted(names, key=str.lower):
            if not is_yohoho_log_name(name):
                continue
            path = os.path.join(folder, name)
            if not os.path.isfile(path):
                continue
            key = chat_log_key(path)
            if not key or key in seen:
                continue
            seen.add(key)
            found.append(path)
    return found


def first_chat_log_path(slots):
    for path in slots:
        if path:
            return path
    return ""


def proper_name_case(text):
    chars = []
    cap_next = True
    for ch in str(text):
        if ch == " " or ch == "-":
            chars.append(ch)
            cap_next = True
        elif cap_next:
            chars.append(ch.upper())
            cap_next = False
        else:
            chars.append(ch.lower())
    return "".join(chars)


def normalize_name_conversions(value):
    pairs = []
    if isinstance(value, (list, tuple)):
        for item in value:
            if isinstance(item, (list, tuple)) and len(item) >= 2:
                pairs.append([str(item[0]), proper_name_case(str(item[1]))])
    return pairs


def use_pp_spacing(options=None):
    if not options:
        return True
    return normalize_text_spacing(options.get("text_spacing")) == TEXT_SPACING_PP


def use_no_padding(options=None):
    if not options:
        return False
    return normalize_text_spacing(options.get("text_spacing")) == TEXT_SPACING_NONE


def text_units(text):
    return sum(CHAR_UNITS.get(ch, DEFAULT_UNITS) for ch in str(text))


def measure_text(text, options=None):
    text = str(text)
    if use_pp_spacing(options):
        return text_units(text)
    return len(text)


def pad_to_units(text, target, side="left"):
    text = str(text)
    units = text_units(text)
    if units >= target:
        return text
    extra = []
    while units < target:
        extra.append(PAD)
        units += SPACE_UNITS
    pad = "".join(extra)
    return pad + text if side == "left" else text + pad


def pad_to_chars(text, target, side="left"):
    text = str(text)
    extra = max(0, int(target) - len(text))
    pad = " " * extra
    return pad + text if side == "left" else text + pad


def pad_fill(count):
    if count <= 0:
        return ""
    total = int(count * PAD_REPEAT + 0.5)
    base, rem = divmod(total, count)
    return "".join(PAD * (base + (1 if i < rem else 0)) for i in range(count))


def pad_left(text, target, options=None):
    text = str(text)
    if use_no_padding(options):
        return text
    if use_pp_spacing(options):
        return pad_to_units(text, target, side="left")
    return pad_to_chars(text, target, side="left")


def pad_right(text, target, options=None):
    text = str(text)
    if use_no_padding(options):
        return text
    if use_pp_spacing(options):
        return pad_to_units(text, target, side="right")
    return pad_to_chars(text, target, side="right")


def blank_measured(text, options=None):
    text = str(text)
    if not text or use_no_padding(options):
        return ""
    if use_pp_spacing(options):
        return pad_to_units("", text_units(text), side="left")
    return " " * len(text)


def cc_column_blank(cc_width, options):
    width = int(cc_width or 0)
    if width <= 0 or use_no_padding(options):
        return ""
    sample = "(" + pad_left(format_value(0), width, options) + ")"
    return blank_measured(sample, options)


def visible_column_order(column_order, options=None, include_cc=True):
    options = options or {}
    show_brackets = bool(options.get("show_brackets", DEFAULT_SETTINGS["show_brackets"]))
    show_avg = bool(options.get("show_avg", DEFAULT_SETTINGS["show_avg"]))
    show_cc = bool(options.get("show_cc", DEFAULT_SETTINGS["show_cc"])) and include_cc
    visible = []
    for key in normalize_column_order(column_order):
        if key == "brackets" and not show_brackets:
            continue
        if key == "avg" and not show_avg:
            continue
        if key == "cc" and not show_cc:
            continue
        visible.append(key)
    return visible


def name_is_rightmost(column_order, options=None, include_cc=True):
    visible = visible_column_order(column_order, options, include_cc)
    return not visible or visible[-1] == "name"


def pad_name(name, target, column_order, options=None, include_cc=True):
    name = str(name)
    if use_no_padding(options):
        return name
    align = normalize_names_align((options or {}).get("names_align"))
    if name_is_rightmost(column_order, options, include_cc) and align == NAMES_ALIGN_LEFT:
        return name
    side = "right" if align == NAMES_ALIGN_LEFT else "left"
    if use_pp_spacing(options):
        return pad_to_units(name, target, side=side)
    return pad_to_chars(name, target, side=side)


THEMES = {
    "dark": {
        "bg": "#1E1E1E",
        "fg": "#F2F2F2",
        "entry_bg": "#2B2B2B",
        "entry_fg": "#F2F2F2",
        "text_bg": "#252526",
        "text_fg": "#F2F2F2",
        "border": "#555555",
        "canvas_bg": "#1E1E1E",
        "tab_bg": "#3A3A3A",
        "tab_fg": "#F2F2F2",
        "tab_active_bg": "#505050",
        "tab_hover_bg": "#464646",
        "tab_strip": "#2A2A2A",
        "tab_divider": "#1A1A1A",
        "chip_bg": "#343434",
    },
}

DUTIES = {
    "carpentry": ("m.vampirate_patches", (-1, 1, 2), "Carp", DUTY_CARP_GAP),
    "haul": ("m.plundered_chests", (1, 1, 1), "TH", DUTY_HAUL_GAP),
    "harvesting": ("m.plundered_chests", (1, 2, 3), "Forage", DUTY_FORAGE_GAP),
    "navigation": ("m.werewolf_moons", DEFAULT_DNAV_SCORES, "Dnav", DUTY_FORAGE_GAP),
}

SECTION_ORDER = ("carpentry", "haul", "harvesting")
SCORED_DUTIES = SECTION_ORDER + ("navigation",)
CC_DUTIES = {"haul", "harvesting"}
TOKEN_ONLY_DUTIES = {"sail", "rigging", "patching", "bilge", "gunnery"}

TOKEN_LABELS = {
    "sail": "Sail",
    "rigging": "Rig",
    "carpentry": "Carp",
    "patching": "Patch",
    "bilge": "Bilge",
    "haul": "TH",
    "gunnery": "Gun",
}

DEFAULT_SETTINGS = {
    "chat_log_paths": ["", "", "", ""],
    "game_folder_paths": ["", ""],
    "timer_mode": "ci",
    "run_on_startup": False,
    "forage_count": "down",
    "timer_low_seconds": 0,
    "timer_format": "1:55",
    "show_brackets": True,
    "show_cc": False,
    "show_avg": True,
    "ask_before_end": True,
    "ask_before_end": True,
    "auto_new_run": True,
    "auto_convert_clipboard": True,
    "show_startup_popup": True,
    "remember_window_size": False,
    "text_style": TEXT_STYLE_NOTEPAD,
    "text_spacing": TEXT_SPACING_PP,
    "names_align": NAMES_ALIGN_LEFT,
    "column_order": ["number", "name", "brackets", "avg", "cc"],
    "show_sheet_tab": False,
    "ocean": "Emerald",
    "sheet_format": SHEET_FORMAT_BOTH,
    "timer_visibility": TIMER_VIS_SHOW,
    "show_plank_button": False,
    "show_rumble_button": False,
    "show_dnav_100": DNAV_DISPLAY_GREEN,
    "dnav_scores": list(DEFAULT_DNAV_SCORES),
    "timer_only_mode": False,
    "split_long_text": True,
    "step_split_on_paste": True,
    "convert_on_sheet_tab": True,
    "convert_on_normal_tabs": False,
    "name_conversions": [],
    "show_na_toggle": False,
    "save_run_history": False,
    "history_file_type": "txt",
    "plank_swabbie_reminder": True,
    "sound_dnav_volume": 50,
    "sound_dnav_complete": True,
    "sound_plank_volume": 50,
    "sound_plank_swabbie": True,
}

STARTUP_POPUP_TEXT = """
Welcome! 

Select your chat log in settings. This is needed for the timer.

Double click the duty report and Ctrl+V in chat. The program will auto-convert your clipboard.

WW, Lair and CI duty reports are saved in tabs.

The program will create a settings file. Keep it in the same folder and do not rename it.
You can find the past 10 runs saved in this file.

Warning! Sometimes the game shows the previous duty report before it switches to the new one.
Delete a tab by right clicking if you get a duplicate.
"""


def normalize_past_runs(runs):
    if isinstance(runs, str):
        runs = [runs]
    if not isinstance(runs, list):
        return []
    cleaned = []
    for item in runs:
        text = str(item).replace("\r\n", "\n").replace("\r", "\n").strip("\n")
        if text.strip():
            cleaned.append(text)
        if len(cleaned) >= PAST_RUNS_LIMIT:
            break
    return cleaned


def past_run_divider(number):
    return f"---------- {number} ----------"


def is_past_run_divider(line):
    text = line.strip()
    if text and set(text) == {"-"} and len(text) >= 10:
        return True
    return re.fullmatch(r"-{5,}\s+\d+\s+-{5,}", text) is not None


def split_settings_text(text):
    lines = text.splitlines()
    header_at = None
    for index, line in enumerate(lines):
        if line.strip() == PAST_RUNS_HEADER:
            header_at = index
            break
    if header_at is None:
        return text, []
    json_text = "\n".join(lines[:header_at]).rstrip() + "\n"
    runs = []
    current = []

    def flush():
        body = list(current)
        while body and (not body[0].strip() or body[0].lstrip().startswith("#")):
            body.pop(0)
        while body and not body[-1].strip():
            body.pop()
        block = "\n".join(body).strip("\n")
        if block.strip():
            runs.append(block)

    for line in lines[header_at + 1:]:
        if is_past_run_divider(line):
            flush()
            current = []
            continue
        current.append(line)
    flush()
    return json_text, normalize_past_runs(runs)


def format_past_runs_section(runs):
    runs = normalize_past_runs(runs)
    if not runs:
        return ""
    parts = [
        "",
        PAST_RUNS_HEADER,
        "",
    ]
    for index, text in enumerate(runs):
        if index:
            parts.append("")
        parts.extend([past_run_divider(index + 1), "", text])
    return "\n".join(parts) + "\n"


def _divider_number(line):
    match = _HISTORY_DIVIDER_RE.fullmatch(str(line).strip())
    if match:
        return int(match.group(1))
    return None


def first_history_number(path):
    try:
        size = os.path.getsize(path)
        with open(path, "rb") as handle:
            data = handle.read(8192)
    except OSError:
        return 0
    text = data.decode("utf-8", errors="replace")
    lines = text.splitlines()
    if size > len(data) and lines:
        lines = lines[:-1]
    for line in lines:
        number = _divider_number(line)
        if number is not None:
            return number
    return 0


def last_history_number(path):
    try:
        size = os.path.getsize(path)
    except OSError:
        return 0
    if size <= 0:
        return 0
    chunk = 65536
    with open(path, "rb") as handle:
        pos = size
        pending = b""
        while pos > 0:
            read = min(chunk, pos)
            pos -= read
            handle.seek(pos)
            data = handle.read(read) + pending
            parts = data.split(b"\n")
            if pos > 0:
                pending = parts[0]
                lines = parts[1:]
            else:
                pending = b""
                lines = parts
            for raw in reversed(lines):
                number = _divider_number(raw.decode("utf-8", errors="replace"))
                if number is not None:
                    return number
    if pending:
        number = _divider_number(pending.decode("utf-8", errors="replace"))
        if number is not None:
            return number
    return 0


def next_history_number(path):
    try:
        if not os.path.isfile(path) or os.path.getsize(path) == 0:
            return 1
    except OSError:
        return 1
    return max(first_history_number(path), last_history_number(path)) + 1


def history_line_rows(number, text, header=False):
    rows = []
    if header:
        rows.append([HISTORY_HEADER])
        rows.append([""])
    else:
        rows.append([""])
    rows.append([past_run_divider(number)])
    rows.append([""])
    for line in text.split("\n"):
        rows.append(line.split("\t"))
    return rows


def append_history_txt(path, number, text):
    new_file = (not os.path.isfile(path)) or os.path.getsize(path) == 0
    with open(path, "a", encoding="utf-8") as handle:
        if new_file:
            handle.write(HISTORY_HEADER + "\n\n")
        else:
            handle.write("\n")
        handle.write(past_run_divider(number) + "\n\n")
        handle.write(text + "\n")


def append_history_table(path, number, text, delimiter):
    new_file = (not os.path.isfile(path)) or os.path.getsize(path) == 0
    encoding = "utf-8-sig" if new_file else "utf-8"
    with open(path, "a", encoding=encoding, newline="") as handle:
        csv.writer(handle, delimiter=delimiter).writerows(history_line_rows(number, text, header=new_file))


def append_history_tsv(path, number, text):
    append_history_table(path, number, text, "\t")


def normalize_history_file_type(value):
    text = str(value or "").strip().lower().lstrip(".")
    if text in HISTORY_FILE_TYPES:
        return text
    return "txt"


def history_file_path(kind):
    return os.path.join(app_dir(), f"{HISTORY_FILE_STEM}.{normalize_history_file_type(kind)}")


def _xml_cell_text(value):
    return escape("".join(ch for ch in str(value) if ch == "\t" or ord(ch) >= 32))


def _xlsx_column(index):
    index += 1
    letters = []
    while index:
        index, rem = divmod(index - 1, 26)
        letters.append(chr(65 + rem))
    return "".join(reversed(letters))


def _xlsx_sheet_rows(rows, start_row=1):
    sheet_rows = []
    for offset, row in enumerate(rows):
        row_number = start_row + offset
        cells = []
        for col_number, value in enumerate(row):
            if value == "":
                continue
            ref = f"{_xlsx_column(col_number)}{row_number}"
            cells.append(
                f'<c r="{ref}" t="inlineStr"><is><t xml:space="preserve">{_xml_cell_text(value)}</t></is></c>'
            )
        sheet_rows.append(f'<row r="{row_number}">{"".join(cells)}</row>')
    return "".join(sheet_rows)


def write_history_xlsx(path, rows):
    sheet = (
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
        '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
        f'<sheetData>{_xlsx_sheet_rows(rows)}</sheetData></worksheet>'
    )
    workbook = (
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
        '<workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
        'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships">'
        '<sheets><sheet name="History" sheetId="1" r:id="rId1"/></sheets></workbook>'
    )
    package_rels = (
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
        '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
        '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/>'
        "</Relationships>"
    )
    workbook_rels = (
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
        '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
        '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" Target="worksheets/sheet1.xml"/>'
        "</Relationships>"
    )
    content_types = (
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
        '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
        '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
        '<Default Extension="xml" ContentType="application/xml"/>'
        '<Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>'
        '<Override PartName="/xl/worksheets/sheet1.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>'
        "</Types>"
    )
    with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_DEFLATED) as book:
        book.writestr("[Content_Types].xml", content_types)
        book.writestr("_rels/.rels", package_rels)
        book.writestr("xl/workbook.xml", workbook)
        book.writestr("xl/_rels/workbook.xml.rels", workbook_rels)
        book.writestr("xl/worksheets/sheet1.xml", sheet)


def append_history_xlsx(path, text):
    new_file = (not os.path.isfile(path)) or os.path.getsize(path) == 0
    if new_file:
        write_history_xlsx(path, history_line_rows(1, text, header=True))
        return
    with zipfile.ZipFile(path, "r") as book:
        sheet = book.read("xl/worksheets/sheet1.xml").decode("utf-8")
        stored = [(info, book.read(info.filename)) for info in book.infolist() if info.filename != "xl/worksheets/sheet1.xml"]
    if "</sheetData>" not in sheet:
        raise OSError("history spreadsheet has no sheet data")
    dividers = [int(number) for number in _HISTORY_DIVIDER_RE.findall(sheet)]
    number = (max(dividers) if dividers else 0) + 1
    row_numbers = [int(number) for number in re.findall(r'<row r="(\d+)"', sheet)]
    start = (max(row_numbers) if row_numbers else 0) + 1
    extra = _xlsx_sheet_rows(history_line_rows(number, text, header=False), start)
    sheet = sheet.replace("</sheetData>", extra + "</sheetData>", 1)
    tmp = path + ".tmp"
    try:
        with zipfile.ZipFile(tmp, "w", compression=zipfile.ZIP_DEFLATED) as book:
            for info, data in stored:
                book.writestr(info.filename, data)
            book.writestr("xl/worksheets/sheet1.xml", sheet)
        os.replace(tmp, path)
    except Exception:
        try:
            os.remove(tmp)
        except OSError:
            pass
        raise


def append_run_history(text, kind):
    kind = normalize_history_file_type(kind)
    text = str(text).replace("\r\n", "\n").replace("\r", "\n").strip("\n")
    if not text.strip():
        return
    os.makedirs(app_dir(), exist_ok=True)
    path = history_file_path(kind)
    if kind == "xlsx":
        append_history_xlsx(path, text)
        return
    number = next_history_number(path)
    if kind == "tsv":
        append_history_tsv(path, number, text)
    else:
        append_history_txt(path, number, text)


def settings_text_to_json(text):
    kept = []
    for line in text.splitlines():
        if re.fullmatch(r"-{5,}[A-Za-z][A-Za-z &]*-{5,}", line.strip()):
            continue
        kept.append(strip_settings_comment(line))
    return "\n".join(kept)


def strip_settings_comment(line):
    in_string = False
    escape = False
    for index, char in enumerate(line):
        if in_string:
            if escape:
                escape = False
            elif char == "\\":
                escape = True
            elif char == '"':
                in_string = False
            continue
        if char == '"':
            in_string = True
        elif char == "#":
            return line[:index].rstrip()
    return line


def normalize_sound_volume(value):
    try:
        volume = int(round(float(value)))
    except (TypeError, ValueError):
        return 50
    if volume < 0:
        return 0
    if volume > 100:
        return 100
    return volume


_sound_paths = {}
_sound_busy_until = 0.0
_sound_wav_cache = {}


def _embedded_wav(name):
    cached = _sound_wav_cache.get(name)
    if cached is not None:
        return cached
    wav = zlib.decompress(base64.b64decode(_EMBEDDED_SOUNDS[name]))
    _sound_wav_cache[name] = wav
    return wav


def _wav_duration(wav_bytes):
    with wave.open(io.BytesIO(wav_bytes), "rb") as handle:
        rate = handle.getframerate() or 1
        return handle.getnframes() / float(rate)


def _wav_at_volume(wav_bytes, volume):
    volume = normalize_sound_volume(volume)
    if volume >= 100:
        return wav_bytes
    gain = volume / 100.0
    source = io.BytesIO(wav_bytes)
    with wave.open(source, "rb") as handle:
        channels = handle.getnchannels()
        width = handle.getsampwidth()
        rate = handle.getframerate()
        frames = handle.readframes(handle.getnframes())
    if width != 2 or not frames:
        return wav_bytes
    samples = array.array("h")
    samples.frombytes(frames)
    if sys.byteorder != "little":
        samples.byteswap()
    for index in range(len(samples)):
        value = int(samples[index] * gain)
        if value > 32767:
            value = 32767
        elif value < -32768:
            value = -32768
        samples[index] = value
    if sys.byteorder != "little":
        samples.byteswap()
    output = io.BytesIO()
    with wave.open(output, "wb") as handle:
        handle.setnchannels(channels)
        handle.setsampwidth(2)
        handle.setframerate(rate)
        handle.writeframes(samples.tobytes())
    return output.getvalue()


def _sound_file(name, volume):
    volume = normalize_sound_volume(volume)
    key = (name, volume)
    cached = _sound_paths.get(key)
    if cached and os.path.isfile(cached):
        return cached
    folder = os.path.join(tempfile.gettempdir(), "pp-timer-counter-sound")
    os.makedirs(folder, exist_ok=True)
    path = os.path.join(folder, f"{name}-{volume}.wav")
    if not os.path.isfile(path):
        with open(path, "wb") as handle:
            handle.write(_wav_at_volume(_embedded_wav(name), volume))
    _sound_paths[key] = path
    return path


def play_sound(name, volume, preview=False):
    # One play of the embedded recording through normal shared playback.
    # Loudness is applied to this clip only. Windows volume and other programs stay as they are.
    global _sound_busy_until
    if winsound is None or name not in _EMBEDDED_SOUNDS:
        return
    volume = normalize_sound_volume(volume)
    if volume <= 0:
        return
    now = time.monotonic()
    if not preview and now < _sound_busy_until:
        return
    try:
        wav = _embedded_wav(name)
        _sound_busy_until = now + _wav_duration(wav)
        winsound.PlaySound(
            _sound_file(name, volume),
            winsound.SND_FILENAME | winsound.SND_ASYNC | winsound.SND_NODEFAULT,
        )
    except Exception:
        _sound_busy_until = 0.0


def load_settings():
    data = dict(DEFAULT_SETTINGS)
    saved = None
    past_runs = []
    try:
        with open(SETTINGS_FILE, "r", encoding="utf-8") as f:
            raw = f.read()
        json_text, past_runs = split_settings_text(raw)
        saved = json.loads(settings_text_to_json(json_text))
        if isinstance(saved, dict):
            if "timer_mode" not in saved and "mode" in saved:
                saved["timer_mode"] = saved["mode"]
            saved.pop("mode", None)
            data.update(saved)
        else:
            saved = None
    except Exception:
        saved = None
    data.pop("mode", None)
    if data.get("timer_mode") not in TIMER_MODES:
        data["timer_mode"] = DEFAULT_SETTINGS["timer_mode"]
    data.pop("startup_mode", None)
    data["chat_log_paths"] = normalize_chat_log_paths(
        data.get("chat_log_paths"),
        data.get("chat_log_path", ""),
    )
    data["chat_log_path"] = first_chat_log_path(data["chat_log_paths"])
    data["game_folder_paths"] = normalize_game_folder_paths(data.get("game_folder_paths"))
    if data.get("forage_count") not in ("up", "down"):
        data["forage_count"] = DEFAULT_SETTINGS["forage_count"]
    data["timer_low_seconds"] = normalize_timer_low_seconds(data.get("timer_low_seconds", 0))
    data["timer_format"] = normalize_timer_format(data.get("timer_format"))
    data["show_dnav_100"] = normalize_dnav_display(data.get("show_dnav_100"))
    data["dnav_scores"] = normalize_dnav_scores(data.get("dnav_scores"))
    data.pop("ww_rumble_offset", None)
    data["text_style"] = normalize_text_style(data.get("text_style", TEXT_STYLE_NOTEPAD))
    data["text_spacing"] = normalize_text_spacing(data.get("text_spacing", TEXT_SPACING_PP))
    data["names_align"] = normalize_names_align(data.get("names_align", NAMES_ALIGN_LEFT))
    data.pop("player_sort", None)
    data["column_order"] = normalize_column_order(data.get("column_order"))
    data["ocean"] = normalize_ocean(data.get("ocean", DEFAULT_SETTINGS["ocean"]))
    data["sheet_format"] = normalize_sheet_format(data.get("sheet_format", SHEET_FORMAT_BOTH))
    if isinstance(saved, dict) and "timer_visibility" in saved:
        data["timer_visibility"] = normalize_timer_visibility(saved.get("timer_visibility"))
    elif isinstance(saved, dict) and saved.get("hide_timer"):
        data["timer_visibility"] = TIMER_VIS_HIDE
    else:
        data["timer_visibility"] = normalize_timer_visibility(data.get("timer_visibility"))
    data.pop("hide_timer", None)
    data.pop("theme", None)
    data.pop("names_position", None)
    data.pop("show_forage_button", None)
    for key in (
        "run_on_startup",
        "ask_before_end",
        "auto_new_run",
        "auto_convert_clipboard",
        "show_startup_popup",
        "show_brackets",
        "show_cc",
        "show_avg",
        "remember_window_size",
        "show_sheet_tab",
        "show_plank_button",
        "show_rumble_button",
        "timer_only_mode",
        "split_long_text",
        "step_split_on_paste",
        "convert_on_sheet_tab",
        "convert_on_normal_tabs",
        "show_na_toggle",
        "save_run_history",
        "plank_swabbie_reminder",
        "sound_dnav_complete",
        "sound_plank_swabbie",
    ):
        data[key] = bool(data.get(key, DEFAULT_SETTINGS[key]))
    legacy_volume = saved.get("sound_volume") if isinstance(saved, dict) and "sound_volume" in saved else None
    for key in ("sound_dnav_volume", "sound_plank_volume"):
        if isinstance(saved, dict) and key in saved:
            data[key] = normalize_sound_volume(saved.get(key))
        elif legacy_volume is not None:
            data[key] = normalize_sound_volume(legacy_volume)
        else:
            data[key] = normalize_sound_volume(DEFAULT_SETTINGS[key])
    data.pop("sound_volume", None)
    data["history_file_type"] = normalize_history_file_type(data.get("history_file_type"))
    data["name_conversions"] = normalize_name_conversions(data.get("name_conversions"))
    try:
        data["window_width"] = max(WINDOW_MIN_W, int(data.get("window_width", WINDOW_DEFAULT_W)))
    except (TypeError, ValueError):
        data["window_width"] = WINDOW_DEFAULT_W
    try:
        data["window_height"] = max(WINDOW_MIN_H, int(data.get("window_height", WINDOW_DEFAULT_H)))
    except (TypeError, ValueError):
        data["window_height"] = WINDOW_DEFAULT_H
    data.pop("past_runs", None)
    data["past_runs"] = normalize_past_runs(past_runs)
    return data


def save_settings(data):
    data = dict(data)
    past_runs = normalize_past_runs(data.pop("past_runs", []))
    data.pop("theme", None)
    data.pop("names_position", None)
    data.pop("hide_timer", None)
    data.pop("show_forage_button", None)
    data["timer_visibility"] = normalize_timer_visibility(data.get("timer_visibility"))
    data.pop("startup_mode", None)
    data["chat_log_paths"] = normalize_chat_log_paths(
        data.get("chat_log_paths"),
        data.get("chat_log_path", ""),
    )
    data.pop("chat_log_path", None)
    data["game_folder_paths"] = normalize_game_folder_paths(data.get("game_folder_paths"))
    data["sheet_format"] = normalize_sheet_format(data.get("sheet_format"))
    data["save_run_history"] = bool(data.get("save_run_history", False))
    data["history_file_type"] = normalize_history_file_type(data.get("history_file_type"))
    data["dnav_scores"] = normalize_dnav_scores(data.get("dnav_scores"))
    data["name_conversions"] = normalize_name_conversions(data.get("name_conversions"))
    conversions = data.pop("name_conversions", [])
    data.pop("mode", None)
    data.pop("chat_log_path", None)
    data["name_conversions"] = conversions
    folder = app_dir()
    os.makedirs(folder, exist_ok=True)
    body = format_settings(data).rstrip("\n") + "\n"
    section = format_past_runs_section(past_runs)
    if section:
        body += section
    with open(SETTINGS_FILE, "w", encoding="utf-8") as f:
        f.write(body)


def format_chat_log_paths(paths):
    lines = ["["]
    rendered = [json.dumps(path) for path in paths]
    for index, item in enumerate(rendered):
        comma = "," if index < len(rendered) - 1 else ""
        lines.append("  " + item + comma)
    lines.append("]")
    return "\n".join(lines)


def format_name_conversions(pairs):
    if not pairs:
        return "[]"
    lines = ["["]
    last = len(pairs) - 1
    for index, pair in enumerate(pairs):
        left = json.dumps(str(pair[0]) if pair else "")
        right = json.dumps(str(pair[1]) if len(pair) > 1 else "")
        comma = "," if index < last else ""
        lines.append(f"    [{left},{right}]{comma}")
    lines.append("  ]")
    return "\n".join(lines)


def format_column_order(order):
    lines = ["["]
    last = len(order) - 1
    for index, item in enumerate(order):
        comma = "," if index < last else ""
        lines.append("    " + json.dumps(item) + comma)
    lines.append("  ]")
    return "\n".join(lines)


def format_setting_value(key, value):
    if key in ("chat_log_paths", "game_folder_paths"):
        return format_chat_log_paths(value)
    if key == "name_conversions":
        return format_name_conversions(value)
    if key == "column_order":
        return format_column_order(value)
    return json.dumps(value)


def format_settings(data):
    sections = [
        ("Timer", [
            ("timer_only_mode", bool(data.get("timer_only_mode", False)), "#(true,false) Counter, tabs, and clipboard stay off"),
            ("timer_format", data.get("timer_format", "1:55"), "#(115,1:55) 120 timer written as seconds or m:ss"),
            ("timer_mode", data.get("timer_mode", "ci"), "#(ci,lair,ww) Which event the timer listens for"),
            ("timer_visibility", data.get("timer_visibility", TIMER_VIS_SHOW), "#(show,hover,hide) Hide timer? Show, only on mouse over, or hide"),
            ("forage_count", data.get("forage_count", "down"), "#(up,down) Count up from 0 or down from 120"),
            ("timer_low_seconds", normalize_timer_low_seconds(data.get("timer_low_seconds", 0)), "#(0-20) 0 is off. Timer turns red when this many seconds are left"),
            ("show_plank_button", bool(data.get("show_plank_button", False)), "#(true,false) Show the Plank-swabbie button"),
            ("show_rumble_button", bool(data.get("show_rumble_button", False)), "#(true,false) Show the rumble timer button"),
            ("chat_log_paths", data.get("chat_log_paths", ["", "", "", ""]), "#(up to 4 paths) Chat logs the timer reads for start lines"),
            ("game_folder_paths", data.get("game_folder_paths", ["", ""]), "#(up to 2 paths) Game folders scanned for yohoho_*.log files"),
        ]),
        ("General", [
            ("text_style", data.get("text_style", TEXT_STYLE_NOTEPAD), "#(notepad,puzzle_pirates) Notepad is normal text. Puzzle Pirates uses the in-game font"),
            ("ask_before_end", bool(data.get("ask_before_end", True)), "#(true,false) Ask before ending a run"),
            ("auto_new_run", bool(data.get("auto_new_run", True)), "#(true,false) Start a new run right after one ends"),
            ("auto_convert_clipboard", bool(data.get("auto_convert_clipboard", True)), "#(true,false) Replace the clipboard with the converted report"),
            ("remember_window_size", bool(data.get("remember_window_size", False)), "#(true,false) Reopen at the last window size"),
            ("window_width", int(data.get("window_width", WINDOW_DEFAULT_W)), "#(pixels) Saved window width"),
            ("window_height", int(data.get("window_height", WINDOW_DEFAULT_H)), "#(pixels) Saved window height"),
            ("run_on_startup", bool(data.get("run_on_startup", False)), "#(true,false) Start the program when Windows starts"),
            ("show_startup_popup", bool(data.get("show_startup_popup", True)), "#(true,false) Show the welcome message on startup"),
            ("dnav_scores", normalize_dnav_scores(data.get("dnav_scores")), "#(3 numbers) Points for each Dnav bracket, left to right"),
        ]),
        ("Sound & alerts", [
            ("show_dnav_100", normalize_dnav_display(data.get("show_dnav_100", DNAV_DISPLAY_SHOW)), "#(show + grey,show + green,hide) 100% when Dnav is done, grey, green, or hidden"),
            ("sound_dnav_volume", normalize_sound_volume(data.get("sound_dnav_volume", DEFAULT_SETTINGS["sound_dnav_volume"])), "#(0-100) Volume when WW Dnav is complete"),
            ("sound_dnav_complete", bool(data.get("sound_dnav_complete", True)), "#(true,false) Play a sound when WW Dnav is complete"),
            ("plank_swabbie_reminder", bool(data.get("plank_swabbie_reminder", True)), "#(true,false) Visual alert when it is time to plank a CI swabbie"),
            ("sound_plank_volume", normalize_sound_volume(data.get("sound_plank_volume", DEFAULT_SETTINGS["sound_plank_volume"])), "#(0-100) Volume when it is time to plank a CI swabbie"),
            ("sound_plank_swabbie", bool(data.get("sound_plank_swabbie", True)), "#(true,false) Play a sound when it is time to plank a CI swabbie"),
        ]),
        ("Output", [
            ("text_spacing", data.get("text_spacing", TEXT_SPACING_PP), "#(puzzle_pirates,notepad,none) Spacing used when text is copied"),
            ("names_align", data.get("names_align", NAMES_ALIGN_LEFT), "#(left,right) Which side the player names line up on"),
            ("split_long_text", bool(data.get("split_long_text", True)), "#(true,false) Split copied lines longer than 240 characters"),
            ("step_split_on_paste", bool(data.get("step_split_on_paste", True)), "#(true,false) After Ctrl+V, put the next split piece on the clipboard"),
            ("column_order", data.get("column_order", []), "#(number,name,brackets,avg,cc) Left to right order of copied columns"),
            ("show_brackets", bool(data.get("show_brackets", True)), "#(true,false) Show the [fine,good,excellent] counts"),
            ("show_cc", bool(data.get("show_cc", False)), "#(true,false) Show cumulative CC or IC"),
            ("show_avg", bool(data.get("show_avg", True)), "#(true,false) Show the average score, or points per minute in WW"),
        ]),
        ("Spreadsheet", [
            ("show_sheet_tab", bool(data.get("show_sheet_tab", False)), "#(true,false) Show the spreadsheet tab"),
            ("ocean", data.get("ocean", "Emerald"), "#(Emerald,Cerulean,Meridian,Opal,Jade) Ocean written on sheet rows"),
            ("sheet_format", data.get("sheet_format", SHEET_FORMAT_BOTH), "#(number,both) Score only, or score plus bracket counts"),
            ("show_na_toggle", bool(data.get("show_na_toggle", False)), "#(true,false) Show the NA and dash toggle on each name"),
            None,
            ("convert_on_sheet_tab", bool(data.get("convert_on_sheet_tab", True)), "#(true,false) Rename players on the sheet tab"),
            ("convert_on_normal_tabs", bool(data.get("convert_on_normal_tabs", False)), "#(true,false) Rename players on the normal tabs"),
            ("name_conversions", data.get("name_conversions", []), "#([from,to] pairs) Left name is replaced by the right name"),
            None,
            ("save_run_history", bool(data.get("save_run_history", False)), "#(true,false) Also save every finished run to PP Timer and Counter History"),
            ("history_file_type", normalize_history_file_type(data.get("history_file_type")), "#(txt,tsv,xlsx) File type for PP Timer and Counter History"),
        ]),
    ]
    rows = []
    for title, entries in sections:
        rows.append(("header", title))
        rows.extend(entries)
    last_value = max(index for index, row in enumerate(rows) if isinstance(row, tuple) and row[0] != "header")
    rendered = []
    for index, row in enumerate(rows):
        if row is None:
            rendered.append(None)
            continue
        if row[0] == "header":
            rendered.append(("header", row[1]))
            continue
        key, value, comment = row
        parts = format_setting_value(key, value).split("\n")
        if index != last_value:
            parts[-1] += ","
        prefix = f'  "{key}": {parts[0]}'
        rendered.append(("value", prefix, parts[1:], comment or ""))
    column = max(len(item[1]) for item in rendered if item and item[0] == "value")
    lines = ["{"]
    for item in rendered:
        if item is None:
            lines.append("")
            continue
        if item[0] == "header":
            if len(lines) > 1:
                lines.append("")
            lines.append(f"----------{item[1]}----------")
            lines.append("")
            continue
        _kind, prefix, rest, comment = item
        pad = " " * (column - len(prefix)) + "\t"
        lines.append(prefix + pad + comment)
        lines.extend(rest)
    lines.append("}")
    return "\n".join(lines) + "\n"


def startup_command():
    if getattr(sys, "frozen", False):
        return f'"{os.path.abspath(sys.executable)}"'
    script = os.path.abspath(__file__)
    pythonw = os.path.join(os.path.dirname(sys.executable), "pythonw.exe")
    exe = pythonw if os.path.isfile(pythonw) else sys.executable
    return f'"{exe}" "{script}"'


def is_run_on_startup():
    if winreg is None:
        return False
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, STARTUP_REG_KEY, 0, winreg.KEY_READ) as key:
            winreg.QueryValueEx(key, STARTUP_REG_NAME)
        return True
    except OSError:
        return False


def set_run_on_startup(enabled):
    if winreg is None:
        return False
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, STARTUP_REG_KEY, 0, winreg.KEY_SET_VALUE) as key:
            if enabled:
                winreg.SetValueEx(key, STARTUP_REG_NAME, 0, winreg.REG_SZ, startup_command())
            else:
                try:
                    winreg.DeleteValue(key, STARTUP_REG_NAME)
                except FileNotFoundError:
                    pass
        return True
    except OSError:
        return False


def strip_chat_line(raw):
    line = raw.strip()
    if line.startswith("[") and "]" in line:
        line = line.split("]", 1)[1].strip()
    return line


def latest_chat_message(path):
    if not path or not os.path.isfile(path):
        return ""
    try:
        size = os.path.getsize(path)
        with open(path, "rb") as f:
            f.seek(max(0, size - CHAT_TAIL_BYTES))
            tail = f.read().decode("utf-8", errors="replace")
    except OSError:
        return ""
    for raw in reversed(tail.splitlines()):
        line = strip_chat_line(raw)
        if line:
            return line
    return ""


def score_counts(counts, points):
    total = 0
    for n, p in zip(counts, points):
        total += float(n) * p
    return total


def format_value(value, decimals=None):
    if decimals is None:
        if isinstance(value, float) and not value.is_integer():
            return f"{value:.2f}".rstrip("0").rstrip(".")
        return str(int(round(value)))
    return f"{float(value):.{decimals}f}"


def format_avg_cell(value):
    if isinstance(value, str):
        return value
    return format_value(value, 2)


def format_times(count):
    return f"x{int(count)}"


def format_counts(counts, widths, decimals=None, options=None):
    inner = ",".join(
        pad_left(format_value(n, decimals), w, options) for n, w in zip(counts, widths)
    )
    return "[" + inner + "]"


def pad_counts(counts, length):
    values = [float(n) for n in counts]
    if len(values) < length:
        values.extend([0.0] * (length - len(values)))
    return values[:length]


def mean(values):
    if not values:
        return 0.0
    return sum(values) / len(values)


def is_player_name(name):
    name = str(name).strip()
    return bool(name) and " " not in name


def collapse_maneuver_tokens(tokens):
    tokens = [int(n) for n in tokens]
    if len(tokens) <= 4:
        return tokens
    return tokens[:4] + [sum(tokens[4:])]


def parse_clipboard_json(text):
    text = text.strip()
    if not text.startswith("{"):
        return None
    try:
        data = json.loads(text)
    except json.JSONDecodeError:
        return None
    if not isinstance(data, dict):
        return None
    return data


def duty_player_counts(info, metric_key):
    if not isinstance(info, dict):
        return None
    counts = info.get(metric_key)
    if not isinstance(counts, list) or not counts:
        return None
    return [int(n) for n in counts]


REPORT_META_KEYS = (
    "_na",
    "_na_tab",
    "_na_tab_id",
    "_ww_seconds",
    "_ww_full_seconds",
    "_ww_flat_tab1",
    "_ww_forage_gen",
    "_ww_time_unknown",
    "_ww_time_na",
    "_ww_was_unknown",
    "_ww_baron_haul",
)


def same_report(a, b):
    if not isinstance(a, dict) or not isinstance(b, dict):
        return a == b
    return {key: value for key, value in a.items() if key not in REPORT_META_KEYS} == {
        key: value for key, value in b.items() if key not in REPORT_META_KEYS
    }


def is_duty_entry(data):
    if not isinstance(data, dict):
        return False
    for duty in SCORED_DUTIES:
        metric_key = DUTIES[duty][0]
        block = data.get(duty)
        if not isinstance(block, dict):
            continue
        for info in block.values():
            if duty_player_counts(info, metric_key) is not None:
                return True
    return False


def player_duty_score(duty, counts, options=None):
    points = duty_points(duty, options)
    return score_counts(pad_counts(counts, len(points)), points)


def build_na_tab_entry(entries, serial):
    entry = {"_na": {}, "_na_tab": True, "_na_tab_id": serial}
    flags = entry["_na"]
    for duty in SCORED_DUTIES:
        metric_key = DUTIES[duty][0]
        order = []
        seen = set()
        for data in entries:
            block = data.get(duty) if isinstance(data, dict) else None
            if not isinstance(block, dict):
                continue
            for name, info in block.items():
                if name in seen or duty_player_counts(info, metric_key) is None:
                    continue
                seen.add(name)
                order.append(name)
        if not order:
            continue
        entry[duty] = {name: {metric_key: [0, 0, 0]} for name in order}
        for name in order:
            flags[(duty, name)] = True
    return entry


def apply_lair_th_carp_overlap(data):
    if not isinstance(data, dict) or data.get("_na_tab"):
        return data
    carp_block = data.get("carpentry")
    haul_block = data.get("haul")
    if not isinstance(carp_block, dict) or not isinstance(haul_block, dict):
        return data
    carp_metric = DUTIES["carpentry"][0]
    haul_metric = DUTIES["haul"][0]
    carp_counts = {}
    haul_counts = {}
    for name, info in carp_block.items():
        counts = duty_player_counts(info, carp_metric)
        if counts is not None:
            carp_counts[name] = counts
    for name, info in haul_block.items():
        counts = duty_player_counts(info, haul_metric)
        if counts is not None:
            haul_counts[name] = counts
    drop_carp = set()
    drop_haul = set()
    both_blank = set()
    for name in carp_counts.keys() & haul_counts.keys():
        carp_blank = not any(carp_counts[name])
        haul_blank = not any(haul_counts[name])
        if carp_blank and haul_blank:
            both_blank.add(name)
            drop_carp.add(name)
        elif haul_blank:
            drop_haul.add(name)
        elif carp_blank:
            drop_carp.add(name)
    if not drop_carp and not drop_haul:
        return data
    new_data = dict(data)
    if drop_carp:
        new_carp = dict(carp_block)
        for name in drop_carp:
            new_carp.pop(name, None)
        new_data["carpentry"] = new_carp
    if drop_haul or both_blank:
        new_haul = dict(haul_block)
        for name in drop_haul:
            new_haul.pop(name, None)
        for name in both_blank:
            info = new_haul.get(name)
            if isinstance(info, dict):
                info = dict(info)
                info[haul_metric] = [0, 0, 0]
                new_haul[name] = info
        new_data["haul"] = new_haul
    return new_data


def report_player_names(data):
    names = []
    seen = set()
    if not isinstance(data, dict):
        return names
    duties = []
    for duty in SCORED_DUTIES + tuple(TOKEN_LABELS):
        if duty not in duties:
            duties.append(duty)
    for duty in duties:
        block = data.get(duty)
        if not isinstance(block, dict):
            continue
        for name in block:
            if not is_player_name(name) or name in seen:
                continue
            seen.add(name)
            names.append(name)
    return names


def entry_has_lair_scores(data):
    if not isinstance(data, dict) or data.get("_na_tab"):
        return False
    for duty in ("carpentry", "haul"):
        block = data.get(duty)
        if not isinstance(block, dict):
            continue
        metric = DUTIES[duty][0]
        for info in block.values():
            if duty_player_counts(info, metric) is not None:
                return True
    return False


def with_lair_absent_th(entries):
    prepared = []
    seen_before = []
    seen_set = set()
    haul_metric = DUTIES["haul"][0]
    for original in entries:
        data = original
        if entry_has_lair_scores(original):
            present = set(report_player_names(original))
            missing = [name for name in seen_before if name not in present]
            if missing:
                data = dict(original)
                haul_block = original.get("haul")
                haul_block = dict(haul_block) if isinstance(haul_block, dict) else {}
                for name in missing:
                    if name not in haul_block:
                        haul_block[name] = {haul_metric: [0, 0, 0]}
                data["haul"] = haul_block
        prepared.append(data)
        for name in report_player_names(original):
            if name not in seen_set:
                seen_set.add(name)
                seen_before.append(name)
    return prepared


def prepare_scored_entries(entries):
    return [apply_lair_th_carp_overlap(entry) for entry in with_lair_absent_th(entries)]


def converted_entries(entries, pairs):
    mapping = {}
    for item in pairs or []:
        if isinstance(item, (list, tuple)) and len(item) >= 2:
            alt = str(item[0]).strip()
            main = proper_name_case(str(item[1]).strip())
            if alt and main:
                mapping[alt.lower()] = main
    if not mapping or not entries:
        return entries
    renamed = []
    for entry in entries:
        if not isinstance(entry, dict):
            renamed.append(entry)
            continue
        new_entry = {}
        for duty, block in entry.items():
            if not isinstance(block, dict):
                new_entry[duty] = block
                continue
            merged = {}
            for name, info in block.items():
                target = mapping.get(str(name).strip().lower(), name)
                merged[target] = info
            new_entry[duty] = merged
        if "_na" in entry:
            new_entry["_na"] = dict(entry["_na"])
        if "_ww_seconds" in entry:
            new_entry["_ww_seconds"] = entry["_ww_seconds"]
        if "_ww_full_seconds" in entry:
            new_entry["_ww_full_seconds"] = entry["_ww_full_seconds"]
        if entry.get("_ww_time_unknown"):
            new_entry["_ww_time_unknown"] = True
        if entry.get("_ww_time_na"):
            new_entry["_ww_time_na"] = True
        if entry.get("_ww_baron_haul"):
            new_entry["_ww_baron_haul"] = True
        renamed.append(new_entry)
    return renamed


def collect_duty_players(entries, duty):
    metric_key = DUTIES[duty][0]
    order = []
    seen = set()
    per_entry = []
    for data in entries:
        players = {}
        block = data.get(duty) if isinstance(data, dict) else None
        if isinstance(block, dict):
            for name, info in block.items():
                counts = duty_player_counts(info, metric_key)
                if counts is None:
                    continue
                players[name] = counts
                if name not in seen:
                    seen.add(name)
                    order.append(name)
        per_entry.append(players)
    return order, per_entry


def parse_token_row(duty, info):
    if not isinstance(info, dict):
        return None
    if duty == "gunnery":
        if "cannons_loaded" in info:
            loaded = info.get("cannons_loaded")
            return ("gun", [int(loaded) if loaded is not None else 0])
        if duty in TOKEN_ONLY_DUTIES:
            return ("gun", [0])
        return None
    if duty == "haul":
        if "m.treasure_hauled" in info:
            counts = info.get("m.treasure_hauled")
            if isinstance(counts, list):
                return ("counts", [int(n) for n in counts] or [0])
            return ("counts", [0])
        return None
    if "maneuver_tokens" in info:
        tokens = info.get("maneuver_tokens")
        if isinstance(tokens, list):
            collapsed = collapse_maneuver_tokens(tokens)
            return ("counts", collapsed or [0])
        return ("counts", [0])
    if duty in TOKEN_ONLY_DUTIES:
        return ("counts", [0])
    return None


def collect_token_players(entries, duty):
    order = []
    seen = set()
    per_entry = []
    for data in entries:
        rows = {}
        block = data.get(duty) if isinstance(data, dict) else None
        if isinstance(block, dict):
            for name, info in block.items():
                if not is_player_name(name):
                    continue
                parsed = parse_token_row(duty, info)
                if parsed is None:
                    continue
                rows[name] = parsed
                if name not in seen:
                    seen.add(name)
                    order.append(name)
        per_entry.append(rows)
    return order, per_entry


def _is_na(entry, duty, name):
    if not isinstance(entry, dict):
        return False
    flags = entry.get("_na")
    if not isinstance(flags, dict):
        return False
    return bool(flags.get((duty, name)))


def linked_dash_names(name, pairs):
    text = str(name).strip()
    linked = set()
    lows = set()
    if text:
        linked.add(text)
        lows.add(text.lower())
    changed = True
    while changed:
        changed = False
        for item in pairs or []:
            if not isinstance(item, (list, tuple)) or len(item) < 2:
                continue
            alt = str(item[0]).strip()
            main = str(item[1]).strip()
            if not alt or not main:
                continue
            if alt.lower() not in lows and main.lower() not in lows:
                continue
            for piece in (alt, main):
                piece_low = piece.lower()
                if piece not in linked:
                    linked.add(piece)
                if piece_low not in lows:
                    lows.add(piece_low)
                    changed = True
    return linked


def name_is_dashed(name, dashed_names, pairs=None):
    if not dashed_names:
        return False
    text = str(name).strip()
    if not text:
        return False
    low = text.lower()
    for item in dashed_names:
        if str(item).strip().lower() == low:
            return True
    if not pairs:
        return False
    for linked in linked_dash_names(text, pairs):
        linked_low = linked.lower()
        if linked_low == low:
            continue
        for item in dashed_names:
            if str(item).strip().lower() == linked_low:
                return True
    return False


def displayed_player_name(name, options=None):
    text = str(name)
    options = options or {}
    if name_is_dashed(text, options.get("dashed_names"), options.get("name_conversions")):
        return "-" + text
    return text


def row_score_text(row):
    score = row.get("score")
    if isinstance(score, str):
        return score
    return format_value(score, row.get("score_decimals"))


def fresh_column_pads():
    return {"score": 0, "name": 0, "avg": 0, "cc": 0, "times": 0, "counts": []}


def merge_column_pad(pads, key, width):
    if pads is None:
        return
    pads[key] = max(int(pads.get(key, 0)), int(width or 0))


def merge_count_pads(pads, widths):
    if pads is None:
        return
    counts = pads["counts"]
    for index, width in enumerate(widths):
        width = int(width or 0)
        if index >= len(counts):
            counts.extend([0] * (index + 1 - len(counts)))
        counts[index] = max(counts[index], width)


def shared_width(local, pads, key):
    if not pads:
        return local
    return max(local, int(pads.get(key, 0) or 0))


def shared_count_widths(count_widths, pads):
    if not pads:
        return count_widths
    shared = pads.get("counts") or []
    return [
        max(count_widths[index], shared[index] if index < len(shared) else 0)
        for index in range(len(count_widths))
    ]


def absorb_row_pads(pads, rows, options, show_brackets=False, show_avg=False, show_cc=False, avg_tab=False):
    if pads is None or not rows:
        return
    merge_column_pad(
        pads,
        "score",
        max((measure_text(row_score_text(row), options) for row in rows), default=0),
    )
    merge_column_pad(
        pads,
        "name",
        max((measure_text(displayed_player_name(row["name"], options), options) for row in rows), default=0),
    )
    if show_brackets:
        count_widths = []
        for row in rows:
            counts = row.get("counts")
            if not counts:
                continue
            decimals = row.get("count_decimals")
            for index, number in enumerate(counts):
                width = measure_text(format_value(number, decimals), options)
                if index >= len(count_widths):
                    count_widths.extend([0] * (index + 1 - len(count_widths)))
                count_widths[index] = max(count_widths[index], width)
        merge_count_pads(pads, count_widths)
    if show_avg:
        merge_column_pad(
            pads,
            "avg",
            max((measure_text(format_avg_cell(row.get("stat")), options) for row in rows), default=0),
        )
    if show_cc:
        merge_column_pad(
            pads,
            "cc",
            max((measure_text(format_value(row.get("cc"), row.get("cc_decimals")), options) for row in rows), default=0),
        )
    if avg_tab:
        merge_column_pad(
            pads,
            "times",
            max((measure_text(format_times(row.get("times") or 0), options) for row in rows), default=0),
        )


def apply_column_pads(score_width, name_width, avg_width, cc_width, times_width, count_widths, pads, options):
    if not pads or use_no_padding(options):
        return score_width, name_width, avg_width, cc_width, times_width, count_widths
    return (
        shared_width(score_width, pads, "score"),
        shared_width(name_width, pads, "name"),
        shared_width(avg_width, pads, "avg"),
        shared_width(cc_width, pads, "cc"),
        shared_width(times_width, pads, "times"),
        shared_count_widths(count_widths, pads),
    )


def player_duty_cc(used, duty, name):
    metric_key = DUTIES[duty][0]
    total = 0
    for entry in used:
        if not isinstance(entry, dict):
            continue
        block = entry.get(duty)
        if not isinstance(block, dict) or name not in block:
            continue
        if _is_na(entry, duty, name):
            continue
        counts = duty_player_counts(block.get(name), metric_key)
        if counts is None:
            continue
        total += counts[2] if len(counts) > 2 else 0
    return total


def ww_combined_cc(used, name):
    return player_duty_cc(used, "haul", name) + player_duty_cc(used, "harvesting", name)


def format_duty_player_lines(used, duty, options, avg_tab=False, pads=None, measure_only=False, measure_into=None):
    show_brackets = options.get("show_brackets", DEFAULT_SETTINGS["show_brackets"]) and not avg_tab
    show_cc = options.get("show_cc", DEFAULT_SETTINGS["show_cc"])
    show_avg = options.get("show_avg", DEFAULT_SETTINGS["show_avg"]) and not avg_tab
    ww_mode = normalize_timer_mode(options.get("timer_mode")) == "ww"
    use_ppm = not avg_tab and ww_mode
    combine_ww_cc = ww_mode and duty in ("haul", "harvesting")
    report_seconds = _stored_ww_seconds(used[-1], options) if use_ppm and used else None
    column_order = normalize_column_order(options.get("column_order"))
    points = duty_points(duty, options)
    gap_size = DUTIES[duty][3]
    names, per_entry = collect_duty_players(used, duty)
    if not names:
        return 0 if measure_only else ([], [], 0)
    gap = " " * gap_size
    max_len = 1
    for players in per_entry:
        for counts in players.values():
            max_len = max(max_len, len(counts))
    display_names = names if avg_tab else list(per_entry[-1].keys())
    total_cc = 0
    if duty == "harvesting":
        if combine_ww_cc:
            for name in display_names:
                total_cc += ww_combined_cc(used, name)
        else:
            for name in display_names:
                for players in per_entry:
                    if name in players:
                        counts = pad_counts(players[name], max_len)
                        total_cc += counts[2] if len(counts) > 2 else 0
    rows = []
    for name in display_names:
        present = []
        present_entries = []
        for i, players in enumerate(per_entry):
            if name in players:
                present.append(pad_counts(players[name], max_len))
                present_entries.append(used[i])
        if not present:
            continue
        scores = [score_counts(counts, points) for counts in present]
        ccs = [counts[2] if len(counts) > 2 else 0 for counts in present]
        non_na_scores = []
        non_na_ccs = []
        for sc, cc, ent in zip(scores, ccs, present_entries):
            if not _is_na(ent, duty, name):
                non_na_scores.append(sc)
                non_na_ccs.append(cc)
        if avg_tab:
            display_counts = [mean(col) for col in zip(*present)]
            score = mean(non_na_scores) if non_na_scores else "NA"
            avg_score = score
            stat = avg_score
            cc_value = ww_combined_cc(used, name) if combine_ww_cc else sum(non_na_ccs)
            count_decimals = 2
            score_decimals = 2
            cc_decimals = None
            is_current_na = False
        else:
            current_entry = used[-1]
            current = per_entry[-1].get(name)
            if current is None:
                continue
            is_current_na = _is_na(current_entry, duty, name)
            display_counts = pad_counts(current, max_len)
            score = "NA" if is_current_na else score_counts(display_counts, points)
            avg_score = mean(non_na_scores) if non_na_scores else "NA"
            if use_ppm and is_current_na:
                stat = "NA"
            elif use_ppm:
                ppm = points_per_minute(score, report_seconds)
                stat = "" if ppm is None else ppm
            else:
                stat = avg_score
            cc_value = ww_combined_cc(used, name) if combine_ww_cc else sum(non_na_ccs)
            count_decimals = None
            score_decimals = None
            cc_decimals = None
        rows.append(
            {
                "name": name,
                "counts": display_counts,
                "score": score,
                "avg": avg_score,
                "stat": stat,
                "cc": cc_value,
                "count_decimals": count_decimals,
                "score_decimals": score_decimals,
                "cc_decimals": cc_decimals,
                "is_na": is_current_na,
                "duty": duty,
                "entry": used[-1] if not avg_tab else None,
                "times": len(non_na_scores),
            }
        )
    if not rows:
        return 0 if measure_only else ([], [], total_cc)
    if avg_tab:
        rows.sort(key=lambda row: (-row["score"] if isinstance(row["score"], (int, float)) else 0, row["name"]))
    if measure_only:
        absorb_row_pads(
            measure_into,
            rows,
            options,
            show_brackets=show_brackets,
            show_avg=show_avg,
            show_cc=show_cc and duty in CC_DUTIES,
            avg_tab=avg_tab,
        )
        return max((measure_text(row_score_text(row), options) for row in rows), default=0)
    count_widths = [1] * max_len
    if show_brackets:
        for row in rows:
            if row["counts"] is None:
                continue
            for i, n in enumerate(row["counts"]):
                count_widths[i] = max(
                    count_widths[i],
                    measure_text(format_value(n, row["count_decimals"]), options),
                )
    avg_width = max((measure_text(format_avg_cell(row["stat"]), options) for row in rows), default=1)
    cc_width = max(
        (measure_text(format_value(row["cc"], row["cc_decimals"]), options) for row in rows),
        default=1,
    )
    score_width = max((measure_text(row_score_text(row), options) for row in rows), default=1)
    times_width = 0
    if avg_tab:
        times_width = max(
            (measure_text(format_times(row["times"]), options) for row in rows),
            default=0,
        )
    name_width = max((measure_text(displayed_player_name(row["name"], options), options) for row in rows), default=1)
    score_width, name_width, avg_width, cc_width, times_width, count_widths = apply_column_pads(
        score_width, name_width, avg_width, cc_width, times_width, count_widths, pads, options
    )
    brackets_blank = ""
    if show_brackets:
        sample_decimals = rows[0]["count_decimals"]
        sample = format_counts([0] * len(count_widths), count_widths, sample_decimals, options)
        brackets_blank = blank_measured(sample, options)
    lines = []
    toggles = []
    for row in rows:
        brackets_part = ""
        if show_brackets:
            if row["counts"] is not None:
                brackets_part = format_counts(row["counts"], count_widths, row["count_decimals"], options)
            else:
                brackets_part = brackets_blank
        avg_part = pad_left(format_avg_cell(row["stat"]), avg_width, options) if show_avg else ""
        cc_part = ""
        if show_cc and duty in CC_DUTIES:
            cc_part = "(" + pad_left(format_value(row["cc"], row["cc_decimals"]), cc_width, options) + ")"
        cc_blank = ""
        if show_cc and duty not in CC_DUTIES and pads:
            cc_blank = cc_column_blank(pads.get("cc", 0), options)
        score_part = pad_right(row_score_text(row), score_width, options)
        name_part = pad_name(
            displayed_player_name(row["name"], options),
            name_width,
            column_order,
            options,
            include_cc=(duty in CC_DUTIES),
        )
        parts = []
        for key in column_order:
            if key == "brackets":
                if show_brackets:
                    parts.append(brackets_part)
            elif key == "avg":
                if show_avg:
                    parts.append(avg_part)
            elif key == "cc":
                if show_cc and duty in CC_DUTIES:
                    parts.append(cc_part)
                elif cc_blank:
                    parts.append(cc_blank)
            elif key == "number":
                parts.append(score_part)
            elif key == "name":
                parts.append(name_part)
        line = gap.join(parts)
        if avg_tab:
            times_part = pad_left(format_times(row["times"]), times_width, options)
            line = gap.join((times_part, line)) if line else times_part
        lines.append(line)
        if avg_tab or row.get("entry") is not None:
            toggles.append((len(lines) - 1, row.get("entry"), duty, row["name"]))
    return lines, toggles, total_cc


def format_duty_series(entries, options, through_index=None, avg_tab=False, collect_toggles=None, pads=None):
    if not entries:
        return None
    used = entries if avg_tab or through_index is None else entries[: through_index + 1]
    if not used:
        return None
    used = prepare_scored_entries(used)
    sections = []
    current_line = 0
    mode = normalize_timer_mode(options.get("timer_mode"))

    def emit(lines, toggles):
        nonlocal current_line
        if not lines:
            return
        if collect_toggles is not None:
            for index, entry, duty, name in toggles:
                collect_toggles.append((current_line + index, entry, duty, name))
        sections.append("\n".join(lines))
        current_line += len(lines)

    has_lair_duties = False
    lair_blocks = []
    for duty in ("carpentry", "haul"):
        player_lines, toggles, _cc = format_duty_player_lines(used, duty, options, avg_tab, pads=pads)
        if not player_lines:
            continue
        has_lair_duties = True
        lair_blocks.append((DUTIES[duty][2], player_lines, toggles))

    nav_lines, nav_toggles, _nav_cc = format_duty_player_lines(used, "navigation", options, avg_tab, pads=pads)
    harv_lines, harv_toggles, forage_ccs = format_duty_player_lines(used, "harvesting", options, avg_tab, pads=pads)
    if (
        not avg_tab
        and mode == "ww"
        and has_lair_duties
        and not nav_lines
        and not harv_lines
    ):
        entry = used[-1] if used else None
        is_first = len(used) <= 1
        emit([ww_entry_time_label(entry, is_first, options)], [])
    for label, player_lines, toggles in lair_blocks:
        emit(
            [label, *player_lines],
            [(index + 1, entry, row_duty, name) for index, entry, row_duty, name in toggles],
        )
    if nav_lines or harv_lines:
        block = []
        toggles = []
        classic = has_lair_duties or mode == "lair"
        if not avg_tab:
            if not classic and mode == "ww":
                entry = used[-1] if used else None
                is_first = len(used) <= 1
                block.append(ww_entry_time_label(entry, is_first, options))
            elif harv_lines:
                cc_text = format_value(forage_ccs)
                if mode == "ci":
                    cc_text = f"{cc_text} CC"
                block.append(cc_text)
        if nav_lines:
            block.append("Dnav")
            base = len(block)
            block.extend(nav_lines)
            toggles.extend((base + index, entry, duty, name) for index, entry, duty, name in nav_toggles)
        if harv_lines:
            if classic or mode != "ci" or avg_tab:
                block.append("forage")
            base = len(block)
            block.extend(harv_lines)
            toggles.extend((base + index, entry, duty, name) for index, entry, duty, name in harv_toggles)
        emit(block, toggles)
    if not sections:
        return None
    return "\n".join(sections)


def format_token_series(entries, options, through_index=None, avg_tab=False, collect_toggles=None, pads=None, measure_only=False, measure_into=None):
    if not entries:
        return 0 if measure_only else None
    show_brackets = options.get("show_brackets", DEFAULT_SETTINGS["show_brackets"]) and not avg_tab
    show_cc = bool(options.get("show_cc", DEFAULT_SETTINGS["show_cc"]))
    column_order = normalize_column_order(options.get("column_order"))
    used = entries if avg_tab or through_index is None else entries[: through_index + 1]
    if not used:
        return 0 if measure_only else None
    sections = []
    current_line = 0
    measured = 0
    for duty, label in TOKEN_LABELS.items():
        names, per_entry = collect_token_players(used, duty)
        if not names:
            continue
        display_names = names if avg_tab else list(per_entry[-1].keys())
        rows = []
        for name in display_names:
            present = []
            kinds = []
            for players in per_entry:
                if name in players:
                    kind, counts = players[name]
                    present.append([float(n) for n in counts])
                    kinds.append(kind)
            if not present:
                continue
            kind = kinds[-1]
            max_len = max((len(counts) for counts in present), default=1) or 1
            present = [pad_counts(counts, max_len) for counts in present]
            totals = [sum(counts) for counts in present]
            avg_score = mean(totals)
            if avg_tab:
                display_counts = [mean(col) for col in zip(*present)]
                score = mean(totals)
                count_decimals = 2
                score_decimals = 2
            else:
                current = per_entry[-1].get(name)
                if current is None:
                    continue
                kind, current_counts = current
                display_counts = pad_counts(current_counts, max_len)
                score = sum(display_counts)
                count_decimals = None
                score_decimals = None
            rows.append(
                {
                    "kind": kind,
                    "name": name,
                    "counts": display_counts,
                    "score": score,
                    "avg": avg_score,
                    "count_decimals": count_decimals,
                    "score_decimals": score_decimals,
                    "times": len(present),
                }
            )
        if not rows:
            continue
        if measure_only:
            absorb_row_pads(
                measure_into,
                rows,
                options,
                show_brackets=False,
                show_avg=False,
                show_cc=False,
                avg_tab=avg_tab,
            )
            if show_brackets:
                absorb_row_pads(
                    measure_into,
                    [row for row in rows if row["kind"] == "counts"],
                    options,
                    show_brackets=True,
                    show_avg=False,
                    show_cc=False,
                    avg_tab=False,
                )
            measured = max(measured, max(measure_text(row_score_text(row), options) for row in rows))
            continue
        if avg_tab:
            rows.sort(key=lambda row: (-row["score"], row["name"]))
        times_width = 0
        if avg_tab:
            times_width = max(
                (measure_text(format_times(row["times"]), options) for row in rows),
                default=0,
            )
        times_width = shared_width(times_width, pads, "times") if pads and not use_no_padding(options) else times_width
        lines = [label]
        line_names = [None]
        gun_rows = [row for row in rows if row["kind"] == "gun"]
        count_rows = [row for row in rows if row["kind"] == "counts"]
        if gun_rows:
            score_width = max(measure_text(row_score_text(row), options) for row in gun_rows)
            name_width = max(measure_text(displayed_player_name(row["name"], options), options) for row in gun_rows)
            score_width, name_width, _avg, _cc, _times, _counts = apply_column_pads(
                score_width, name_width, 0, 0, 0, [], pads, options
            )
            cc_blank = cc_column_blank((pads or {}).get("cc", 0), options) if show_cc and pads else ""
            for row in gun_rows:
                score_part = pad_right(row_score_text(row), score_width, options)
                name_part = pad_name(displayed_player_name(row["name"], options), name_width, column_order, options, include_cc=False)
                parts = []
                for key in column_order:
                    if key == "number":
                        parts.append(score_part)
                    elif key == "name":
                        parts.append(name_part)
                    elif key == "cc" and cc_blank:
                        parts.append(cc_blank)
                line = TOKEN_COL_GAP.join(parts)
                if avg_tab:
                    times_part = pad_left(format_times(row["times"]), times_width, options)
                    line = TOKEN_COL_GAP.join((times_part, line)) if line else times_part
                lines.append(line)
                line_names.append(row["name"])
        if count_rows:
            max_len = max((len(row["counts"]) for row in count_rows), default=1) or 1
            count_widths = [1] * max_len
            if show_brackets:
                for row in count_rows:
                    padded = pad_counts(row["counts"], max_len)
                    for i, n in enumerate(padded):
                        count_widths[i] = max(
                            count_widths[i],
                            measure_text(format_value(n, row["count_decimals"]), options),
                        )
            score_width = max(measure_text(row_score_text(row), options) for row in count_rows)
            name_width = max(measure_text(displayed_player_name(row["name"], options), options) for row in count_rows)
            score_width, name_width, _avg, _cc, _times, count_widths = apply_column_pads(
                score_width, name_width, 0, 0, 0, count_widths, pads, options
            )
            cc_blank = cc_column_blank((pads or {}).get("cc", 0), options) if show_cc and pads else ""
            for row in count_rows:
                brackets_part = ""
                if show_brackets:
                    brackets_part = format_counts(
                        pad_counts(row["counts"], max_len),
                        count_widths,
                        row["count_decimals"],
                        options,
                    )
                score_part = pad_right(row_score_text(row), score_width, options)
                name_part = pad_name(displayed_player_name(row["name"], options), name_width, column_order, options, include_cc=False)
                parts = []
                for key in column_order:
                    if key == "brackets":
                        if show_brackets:
                            parts.append(brackets_part)
                    elif key == "number":
                        parts.append(score_part)
                    elif key == "name":
                        parts.append(name_part)
                    elif key == "cc" and cc_blank:
                        parts.append(cc_blank)
                line = TOKEN_COL_GAP.join(parts)
                if avg_tab:
                    times_part = pad_left(format_times(row["times"]), times_width, options)
                    line = TOKEN_COL_GAP.join((times_part, line)) if line else times_part
                lines.append(line)
                line_names.append(row["name"])
        if collect_toggles is not None:
            for offset, player_name in enumerate(line_names):
                if player_name is not None:
                    collect_toggles.append((current_line + offset, None, duty, player_name))
        current_line += len(lines)
        sections.append("\n".join(lines))
    if measure_only:
        return measured
    if not sections:
        return None
    return "\n".join(sections)


def shared_column_pads(entries, options, through_index=None, avg_tab=False):
    if use_no_padding(options):
        return None
    used = entries if avg_tab or through_index is None else entries[: through_index + 1]
    if not used:
        return None
    pads = fresh_column_pads()
    prepared = prepare_scored_entries(used)
    for duty in DUTIES:
        format_duty_player_lines(prepared, duty, options, avg_tab, measure_only=True, measure_into=pads)
    format_token_series(used, options, avg_tab=avg_tab, measure_only=True, measure_into=pads)
    return pads


def format_entries(entries, options, through_index=None, avg_tab=False, collect_toggles=None):
    if not entries:
        return ""
    pads = shared_column_pads(entries, options, through_index, avg_tab)
    token_toggles = [] if collect_toggles is not None and avg_tab else None
    token_text = format_token_series(entries, options, through_index, avg_tab, collect_toggles=token_toggles, pads=pads)
    duty_toggles = [] if collect_toggles is not None else None
    duty_text = format_duty_series(entries, options, through_index, avg_tab, duty_toggles, pads=pads)
    if token_text and duty_text:
        body = token_text + "\n" + duty_text
    else:
        body = token_text or duty_text or ""
    if collect_toggles is not None:
        if token_toggles:
            collect_toggles.extend(token_toggles)
        shift = len(token_text.split("\n")) if token_text and duty_text else 0
        if duty_toggles:
            for line, entry, duty, name in duty_toggles:
                collect_toggles.append((line + shift, entry, duty, name))
        if avg_tab and body:
            for index, item in enumerate(list(collect_toggles)):
                collect_toggles[index] = (item[0] + 2, item[1], item[2], item[3])
    if avg_tab and body:
        used = entries if through_index is None else entries[: through_index + 1]
        n = len(used)
        noun = "fray" if n == 1 else "frays"
        return f"averages from {n} {noun}\n\n" + body
    return body


def format_sheet_counts(counts):
    inner = ",".join(format_value(n) for n in counts)
    return "[" + inner + "]"


def ww_printout_time_cells(entries):
    stored = []
    any_ww = False
    for entry in entries:
        unknown = isinstance(entry, dict) and bool(entry.get("_ww_time_unknown"))
        na_time = isinstance(entry, dict) and bool(entry.get("_ww_time_na"))
        seconds = None if unknown or na_time else _stored_ww_seconds(entry, None)
        if unknown or na_time or seconds is not None:
            any_ww = True
        stored.append((unknown, seconds))
    if not any_ww:
        return None
    cells = []
    for index, (unknown, seconds) in enumerate(stored):
        entry = entries[index]
        if isinstance(entry, dict) and entry.get("_ww_time_na"):
            cells.append("NA")
        elif unknown:
            cells.append(ww_missing_time_label(index == 0))
        elif seconds is None:
            cells.append("")
        else:
            cells.append(format_ww_report_seconds(seconds))
    return cells


def sheet_history_label(duty, time_cells):
    label = SHEET_SECTION_LABELS[duty]
    if not time_cells:
        return label
    return "\t".join([label, "", "", *time_cells])


def format_sheet_entries(entries, ocean, sheet_format=None, dashed_names=None, name_conversions=None, collect_toggles=None, include_ww_times=False, label_single_forage=False, dnav_scores=None):
    if not entries:
        return ""
    used = prepare_scored_entries(entries)
    ocean = normalize_ocean(ocean)
    include_brackets = normalize_sheet_format(sheet_format) != SHEET_FORMAT_NUMBER
    date_text = datetime.date.today().strftime("%m/%d/%Y")
    dash_options = {"dashed_names": dashed_names, "name_conversions": name_conversions}
    score_options = {"dnav_scores": normalize_dnav_scores(dnav_scores)}
    built = []
    for duty in SHEET_SECTION_ORDER:
        names, per_entry = collect_duty_players(used, duty)
        if not names:
            continue
        rows = []
        for name in names:
            parts = [date_text, displayed_player_name(name, dash_options), ocean]
            for i, players in enumerate(per_entry):
                counts = players.get(name)
                entry = used[i]
                if (isinstance(entry, dict) and entry.get("_na_tab")) or counts is None:
                    parts.append("NA")
                elif _is_na(entry, duty, name):
                    if include_brackets:
                        parts.append(f"NA   {format_sheet_counts(counts)}")
                    else:
                        parts.append("NA")
                else:
                    score = player_duty_score(duty, counts, score_options)
                    if include_brackets:
                        parts.append(f"{format_value(score)}   {format_sheet_counts(counts)}")
                    else:
                        parts.append(format_value(score))
            rows.append((name, "\t".join(parts)))
        built.append((duty, rows))
    if not built:
        return ""
    time_cells = ww_printout_time_cells(used) if include_ww_times else None

    def note(index, duty, name):
        if collect_toggles is not None:
            collect_toggles.append((index, None, duty, name))

    if len(built) == 1 and built[0][0] == "harvesting" and not time_cells and not label_single_forage:
        duty, rows = built[0]
        for index, (name, _text) in enumerate(rows):
            note(index, duty, name)
        return "\n".join(text for _name, text in rows)
    annotated = []
    for duty, rows in built:
        annotated.append((None, None, ""))
        annotated.append((None, None, sheet_history_label(duty, time_cells)))
        annotated.append((None, None, ""))
        for name, text in rows:
            annotated.append((duty, name, text))
        annotated.append((None, None, ""))
    while annotated and annotated[0][2] == "":
        annotated.pop(0)
    while annotated and annotated[-1][2] == "":
        annotated.pop()
    annotated.append((None, None, ""))
    for index, (duty, name, _text) in enumerate(annotated):
        if name is not None:
            note(index, duty, name)
    return "\n".join(text for _duty, _name, text in annotated)


def try_convert(text, options=None, prior_entries=None):
    data = parse_clipboard_json(text)
    if data is None:
        return None, None
    options = options or {
        "show_brackets": DEFAULT_SETTINGS["show_brackets"],
        "show_cc": DEFAULT_SETTINGS["show_cc"],
        "show_avg": DEFAULT_SETTINGS["show_avg"],
        "column_order": list(DEFAULT_COLUMN_ORDER),
        "text_spacing": DEFAULT_SETTINGS["text_spacing"],
        "names_align": DEFAULT_SETTINGS["names_align"],
        "dnav_scores": list(DEFAULT_DNAV_SCORES),
    }
    if is_duty_entry(data) and normalize_timer_mode(options.get("timer_mode")) == "ww":
        if "_ww_seconds" not in data and not data.get("_ww_time_unknown"):
            baron_seconds = options.get("ww_baron_haul_seconds")
            if baron_seconds is not None:
                data["_ww_seconds"] = float(baron_seconds)
                data["_ww_full_seconds"] = float(baron_seconds)
                data["_ww_baron_haul"] = True
            else:
                seconds = _stored_ww_seconds(None, options)
                if not prior_entries:
                    data["_ww_seconds"] = float(TIMER_MAX_SECONDS)
                elif seconds is not None:
                    data["_ww_full_seconds"] = seconds
                    data["_ww_seconds"] = seconds
                else:
                    data["_ww_time_unknown"] = True
    if is_duty_entry(data) and prior_entries:
        series = list(prior_entries) + [data]
        formatted = format_entries(series, options, through_index=len(series) - 1, avg_tab=False)
    else:
        formatted = format_entries([data], options, through_index=0, avg_tab=False)
    if not formatted:
        return None, None
    return data, formatted


def format_rumble_clock(value):
    sign = "-" if value < 0 else ""
    minutes, seconds = divmod(abs(int(value)), 60)
    return f"{sign}{minutes}:{seconds:02d}"


TIMER_FORMAT_PLAIN = "115"
TIMER_FORMAT_CLOCK = "1:55"


def dnav_score_number(value):
    if isinstance(value, bool) or isinstance(value, (list, tuple, dict)):
        return None
    if isinstance(value, str):
        value = value.strip()
        if not value:
            return None
    try:
        number = float(value)
    except (TypeError, ValueError):
        return None
    if not math.isfinite(number):
        return None
    if number.is_integer():
        return int(number)
    return number


def normalize_dnav_scores(value):
    items = value
    if isinstance(value, str):
        items = [part.strip() for part in value.split(",")]
    if not isinstance(items, (list, tuple)) or len(items) != 3:
        return list(DEFAULT_DNAV_SCORES)
    scores = []
    for item in items:
        number = dnav_score_number(item)
        if number is None:
            return list(DEFAULT_DNAV_SCORES)
        scores.append(number)
    return scores


def duty_points(duty, options=None):
    if duty == "navigation":
        raw = DEFAULT_DNAV_SCORES
        if isinstance(options, dict) and "dnav_scores" in options:
            raw = options.get("dnav_scores")
        return tuple(normalize_dnav_scores(raw))
    return DUTIES[duty][1]


def normalize_dnav_display(value):
    if value is True or value in (DNAV_DISPLAY_SHOW, "show"):
        return DNAV_DISPLAY_SHOW
    if value == DNAV_DISPLAY_GREEN:
        return DNAV_DISPLAY_GREEN
    if value is False or value == DNAV_DISPLAY_HIDE:
        return DNAV_DISPLAY_HIDE
    return DNAV_DISPLAY_SHOW


def normalize_timer_low_seconds(value):
    if isinstance(value, str) and value.strip().lower() in ("", "off", "none"):
        return 0
    try:
        number = int(round(float(value)))
    except (TypeError, ValueError):
        return 0
    if number < 1:
        return 0
    if number > TIMER_LOW_MAX_SECONDS:
        return TIMER_LOW_MAX_SECONDS
    return number


def timer_low_seconds_label(value):
    seconds = normalize_timer_low_seconds(value)
    if seconds <= 0:
        return "off"
    if seconds == 1:
        return "1 second"
    return f"{seconds} seconds"


def normalize_timer_format(value):
    if value == TIMER_FORMAT_PLAIN:
        return TIMER_FORMAT_PLAIN
    return TIMER_FORMAT_CLOCK


def format_forage_seconds(value, timer_format):
    value = int(value)
    if value < 0:
        value = 0
    if normalize_timer_format(timer_format) != TIMER_FORMAT_CLOCK:
        return str(value)
    minutes, seconds = divmod(value, 60)
    return f"{minutes}:{seconds:02d}"


def ww_rumble_shown_seconds(elapsed):
    return math.trunc(float(elapsed) - WW_RUMBLE_OFFSET)


def parse_chart_left(key):
    match = CHART_LEFT_RE.search(key)
    if not match:
        return None
    return match.group(1)


def parse_ww_stations(key):
    match = WW_STATIONS_RE.match(key)
    if not match:
        return None
    total = int(match.group(2))
    if total <= 0:
        return None
    return int(match.group(1)), total


def ww_allotted_seconds(standing, total):
    bonus = 0.0
    if standing is not None and total:
        bonus = (float(standing) / float(total)) * WW_SURVIVAL_BONUS_SECONDS
    return round(float(TIMER_MAX_SECONDS) + bonus, 1)


def show_ww_tab1_seconds(entry):
    if not isinstance(entry, dict):
        return
    if entry.get("_ww_baron_haul"):
        return
    unknown = bool(entry.get("_ww_time_unknown"))
    if entry.get("_ww_seconds") is None and entry.get("_ww_full_seconds") is None and not unknown:
        return
    if unknown:
        entry["_ww_was_unknown"] = True
        entry.pop("_ww_time_unknown", None)
    elif entry.get("_ww_full_seconds") is None:
        entry["_ww_full_seconds"] = entry.get("_ww_seconds")
    entry["_ww_seconds"] = float(TIMER_MAX_SECONDS)
    entry["_ww_flat_tab1"] = True


def restore_ww_full_seconds(entry):
    if not isinstance(entry, dict) or not entry.get("_ww_flat_tab1"):
        return
    if entry.get("_ww_was_unknown"):
        entry.pop("_ww_seconds", None)
        entry["_ww_time_unknown"] = True
        entry.pop("_ww_was_unknown", None)
    else:
        full = entry.get("_ww_full_seconds")
        if full is not None:
            entry["_ww_seconds"] = full
    entry["_ww_flat_tab1"] = False


def ww_entry_time_label(entry, is_first, options=None):
    if isinstance(entry, dict) and entry.get("_ww_time_na"):
        return "NA"
    unknown = isinstance(entry, dict) and bool(entry.get("_ww_time_unknown"))
    seconds = None if unknown else _stored_ww_seconds(entry, options)
    if unknown or seconds is None:
        return ww_missing_time_label(is_first)
    if is_first and (not isinstance(entry, dict) or "_ww_seconds" not in entry):
        return ww_missing_time_label(True)
    return format_ww_report_seconds(seconds)


def ww_missing_time_label(is_first):
    if is_first:
        return format_ww_report_seconds(TIMER_MAX_SECONDS)
    return WW_UNKNOWN_TIME_LABEL


def format_ww_report_seconds(seconds):
    total = round(float(seconds), 1)
    if total < 0:
        total = 0.0
    minutes = int(total // 60)
    remain = round(total - minutes * 60, 1)
    if remain >= 60:
        minutes += 1
        remain = 0.0
    if remain == int(remain):
        sec = f"{int(remain):02d}"
    else:
        sec = f"{remain:04.1f}"
    return f"{minutes}:{sec}"


def format_ww_total_clock(seconds):
    total = round(float(seconds), 1)
    if total < 0:
        total = 0.0
    minutes = int(total // 60)
    remain = round(total - minutes * 60, 1)
    if remain >= 60:
        minutes += 1
        remain = 0.0
    return f"{minutes}:{remain:04.1f}"


def points_per_minute(score, seconds):
    if seconds is None:
        return None
    clock = format_ww_report_seconds(seconds)
    try:
        mins, secs = clock.split(":", 1)
        total = int(mins) * 60 + float(secs)
        value = float(score)
    except (TypeError, ValueError):
        return None
    if total <= 0:
        return None
    return value * 60.0 / total


def normalize_timer_mode(mode):
    return mode if mode in TIMER_MODES else "ci"


def next_timer_mode(mode):
    mode = normalize_timer_mode(mode)
    return TIMER_MODES[(TIMER_MODES.index(mode) + 1) % len(TIMER_MODES)]


def timer_mode_style(mode):
    mode = normalize_timer_mode(mode)
    if mode == "lair":
        return "#7B0000", "#4E0000", "Lair"
    if mode == "ww":
        return "#0E7C86", "#08555C", "WW"
    return "#196A33", "#104521", "CI"


def crew_player_count(entries):
    seen = set()
    for entry in entries or []:
        for name in report_player_names(entry):
            seen.add(str(name).strip().lower())
    return len(seen)


def plank_swabbie_due(entries, timer_mode):
    if normalize_timer_mode(timer_mode) != "ci" or not entries:
        return False
    players = crew_player_count(entries)
    tab_number = len(entries)
    if tab_number == 2 and players in (1, 2, 3):
        return True
    return tab_number == 4 and players in (1, 2)


def chat_exact_key(line):
    return (
        str(line or "")
        .replace("\u2019", "'")
        .replace("\u2018", "'")
        .strip()
        .lower()
    )


def _stored_ww_seconds(entry, options):
    raw = None
    if isinstance(entry, dict) and (entry.get("_ww_time_unknown") or entry.get("_ww_time_na")):
        return None
    if isinstance(entry, dict) and entry.get("_ww_seconds") is not None:
        raw = entry.get("_ww_seconds")
    elif options:
        raw = options.get("ww_report_seconds")
    if raw is None:
        return None
    try:
        return float(raw)
    except (TypeError, ValueError):
        return None


def rumble_insta_size(value):
    minute = 0 if value < 0 else int(value) // 60
    if minute >= len(RUMBLE_INSTA_SIZE) - 1:
        return RUMBLE_INSTA_SIZE[-1]
    return RUMBLE_INSTA_SIZE[minute]


def _strip_cumulative_cc(line):
    return re.sub(r"\s*\([^)]*\)", "", line).rstrip()


def _is_cumulative_header(line):
    text = line.strip()
    if text.endswith(" CC"):
        text = text[:-3].rstrip()
    if not text:
        return False
    try:
        float(text)
    except ValueError:
        return False
    return True


_SECTION_HEADERS = frozenset({
    "Carp",
    "TH",
    "Dnav",
    "forage",
    "Sail",
    "Rig",
    "Patch",
    "Bilge",
    "Gun",
})


def _is_section_header(line):
    return line.strip() in _SECTION_HEADERS


def _plain_fray_header(fray_number):
    if not fray_number:
        return ""
    return f"fray-{int(fray_number)}\n"


def _split_marker(index, count, fray_number):
    marker = f"{index}/{count}"
    if fray_number and index == 1:
        return f"fray-{int(fray_number)}{FRAY_MARKER_GAP}{marker}"
    return marker


def _marker_reserve(fray_number):
    marker = _split_marker(1, 99, fray_number)
    return len(marker) + 1


def _pack_parts(lines, reserve=None):
    if reserve is None:
        reserve = _marker_reserve(None)
    limit = SPLIT_AT - reserve
    if limit < 1:
        limit = 1
    parts = []
    current = []
    for line in lines:
        trial = current + [line]
        if current and len("\n".join(trial)) > limit:
            carried = []
            while current and _is_section_header(current[-1]):
                carried.append(current.pop())
            carried.reverse()
            if current:
                parts.append(current)
            current = carried + [line]
        else:
            current.append(line)
    if current:
        parts.append(current)
    return parts


def _indexed_split_bodies(lines, reserve=None):
    groups = _pack_parts(lines, reserve)
    cursor = 0
    bodies = []
    for group_index, group in enumerate(groups):
        kept = []
        for offset, line in enumerate(group):
            if group_index != 0 and _is_cumulative_header(line):
                continue
            kept.append((cursor + offset, line))
        cursor += len(group)
        while kept and kept[0][1] == "":
            kept.pop(0)
        while kept and kept[-1][1] == "":
            kept.pop()
        if kept:
            bodies.append(kept)
    return bodies


def _split_bodies(text, enabled, fray_number=None):
    text = str(text or "").replace("\r\n", "\n").replace("\r", "\n")
    header = _plain_fray_header(fray_number)
    if not enabled or len(header) + len(text) <= PASTE_LIMIT:
        return text, None
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    if not lines:
        return text, None
    bodies = _indexed_split_bodies(lines, _marker_reserve(fray_number))
    if len(bodies) <= 1:
        return text, None
    return text, bodies


def split_long_text(text, enabled, fray_number=None):
    text, bodies = _split_bodies(text, enabled, fray_number)
    if not bodies:
        header = _plain_fray_header(fray_number) if text else ""
        return header + text if header else text
    count = len(bodies)
    rendered = []
    for index, body in enumerate(bodies, start=1):
        marker = _split_marker(index, count, fray_number)
        body_text = "\n".join(line for _line_index, line in body)
        rendered.append(marker + "\n" + body_text)
    return "\n\n".join(rendered) + "\n"


def _clipboard_piece(bodies, index, fray_number=None):
    body_text = "\n".join(line for _line_index, line in bodies[index])
    marker = _split_marker(index + 1, len(bodies), fray_number)
    return marker + "\n" + body_text


def clipboard_split_pieces(text, enabled, fray_number=None):
    _text, bodies = _split_bodies(text, enabled, fray_number)
    if not bodies:
        return None
    return [_clipboard_piece(bodies, index, fray_number) for index in range(len(bodies))]


def clipboard_split_text(text, enabled, fray_number=None):
    text, bodies = _split_bodies(text, enabled, fray_number)
    if not bodies:
        header = _plain_fray_header(fray_number) if text else ""
        return header + text if header else text
    return _clipboard_piece(bodies, 0, fray_number)


def clipboard_piece_index(current, pieces):
    key = str(current or "").replace("\r\n", "\n").replace("\r", "\n")
    for index, piece in enumerate(pieces or []):
        if str(piece).replace("\r\n", "\n").replace("\r", "\n") == key:
            return index
    return None


def copy_split_labels(count):
    count = int(count)
    if count <= 1:
        return None
    shown = min(count, COPY_SPLIT_CAP)
    if count <= 4:
        return [f"{index}/{count}" for index in range(1, shown + 1)]
    return [str(index) for index in range(1, shown + 1)]


def copy_part_widths(count, width=COPY_BUTTON_WIDTH, gap=TAB_DIVIDER_WIDTH):
    count = int(count)
    if count <= 1:
        return [width]
    total_gap = gap * (count - 1)
    base = (width - total_gap) // count
    extra = (width - total_gap) % count
    return [base + (1 if index < extra else 0) for index in range(count)]


def na_line_map_after_split(text, enabled, fray_number=None):
    _text, bodies = _split_bodies(text, enabled, fray_number)
    if not bodies:
        return None
    count = len(bodies)
    mapping = {}
    new_index = 0
    for body_index, body in enumerate(bodies):
        new_index += 1
        for line_index, _line in body:
            mapping[line_index] = new_index
            new_index += 1
        if body_index != count - 1:
            new_index += 1
    return mapping


def _round_rect_points(x1, y1, x2, y2, r):
    return [
        x1 + r, y1, x2 - r, y1, x2, y1, x2, y1 + r,
        x2, y2 - r, x2, y2, x2 - r, y2, x1 + r, y2,
        x1, y2, x1, y2 - r, x1, y1 + r, x1, y1,
    ]


class ToggleSwitch(tk.Canvas):
    def __init__(self, parent, command=None, value=True, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=72, height=36, highlightthickness=0, bg=colors["canvas_bg"], **kwargs)
        self.command = command
        self.value = value
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["canvas_bg"])
        self.draw()

    def set_value(self, value):
        self.value = bool(value)
        self.draw()

    def draw(self):
        self.delete("all")
        color = "#4CD964" if self.value else "#FF3B30"
        self.create_polygon(_round_rect_points(2, 2, 70, 34, 17), smooth=True, fill=color, outline=self.theme["border"])
        r = 13
        cx = 54 if self.value else 18
        cy = 18
        self.create_oval(cx - r, cy - r, cx + r, cy + r, fill="white", outline="#EEEEEE")

    def toggle(self, _event=None):
        self.value = not self.value
        self.draw()
        if self.command:
            self.command(self.value)


class ModeToggle(tk.Canvas):
    WIDTH = 92
    HEIGHT = 36

    def __init__(self, parent, command=None, mode="ci", theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=self.WIDTH, height=self.HEIGHT, highlightthickness=0, bg=colors["canvas_bg"], cursor="hand2", **kwargs)
        self.command = command
        self.mode = normalize_timer_mode(mode)
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["canvas_bg"])
        self.draw()

    def set_mode(self, mode):
        self.mode = normalize_timer_mode(mode)
        self.draw()

    def draw(self):
        self.delete("all")
        color, _border, text = timer_mode_style(self.mode)
        self.create_polygon(_round_rect_points(2, 2, self.WIDTH - 2, self.HEIGHT - 2, 17), smooth=True, fill=color, outline=self.theme["border"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text=text, fill="white", font=("Segoe UI", 12, "bold"))

    def toggle(self, _event=None):
        self.mode = next_timer_mode(self.mode)
        self.draw()
        if self.command:
            self.command(self.mode)


class CompactModeToggle(tk.Canvas):
    WIDTH = 30
    HEIGHT = 30

    def __init__(self, parent, command=None, mode="ci", theme=None, **kwargs):
        super().__init__(
            parent,
            width=self.WIDTH,
            height=self.HEIGHT,
            highlightthickness=0,
            bd=0,
            bg=TIMER_BG,
            cursor="hand2",
            **kwargs,
        )
        self.command = command
        self.mode = normalize_timer_mode(mode)
        self.theme = theme or THEMES["dark"]
        self.dimmed = False
        self.backdrop = TIMER_BG
        self._scrim = None
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_backdrop(self, color):
        if self.backdrop == color:
            return
        self.backdrop = color
        self.draw()

    def set_dimmed(self, dimmed):
        dimmed = bool(dimmed)
        if self.dimmed == dimmed:
            return
        self.dimmed = dimmed
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.draw()

    def set_mode(self, mode):
        self.mode = normalize_timer_mode(mode)
        self.draw()

    def draw(self):
        self.delete("all")
        color, border, text = timer_mode_style(self.mode)
        self.configure(bg=self.backdrop)
        self.create_rectangle(0, 0, self.WIDTH - 1, self.HEIGHT - 1, fill=color, outline=border, width=1)
        for x, y in ((0, 0), (self.WIDTH - 1, 0), (0, self.HEIGHT - 1), (self.WIDTH - 1, self.HEIGHT - 1)):
            self.create_rectangle(x, y, x, y, fill=self.backdrop, outline=self.backdrop)
        self.create_text(
            self.WIDTH // 2,
            self.HEIGHT // 2,
            text=text,
            fill="white",
            font=("Segoe UI", 8, "bold"),
        )
        if self.dimmed:
            if self._scrim is None:
                self._scrim = mode_toggle_scrim_photo()
            self.create_image(0, 0, image=self._scrim, anchor="nw")

    def toggle(self, _event=None):
        self.mode = next_timer_mode(self.mode)
        self.draw()
        if self.command:
            self.command(self.mode)


class GearButton(tk.Canvas):
    SIZE = GEAR_SIZE

    def __init__(self, parent, command=None, **kwargs):
        super().__init__(
            parent,
            width=self.SIZE,
            height=self.SIZE,
            highlightthickness=0,
            bd=0,
            bg=TIMER_BG,
            cursor="hand2",
            **kwargs,
        )
        self.command = command
        self.backdrop = TIMER_BG
        self.bind("<Button-1>", self.click)
        self._draw()

    def set_backdrop(self, color):
        if self.backdrop == color:
            return
        self.backdrop = color
        self._draw()

    def click(self, _event=None):
        if self.command:
            self.command()

    def _draw(self):
        self.delete("all")
        cx = cy = self.SIZE / 2
        teeth = 8
        outer = 11
        inner = 7.4
        points = []
        for i in range(teeth):
            base = -math.pi / 2 + i * (2 * math.pi / teeth)
            half = math.pi / teeth
            points.extend((
                cx + inner * math.cos(base - half * 0.72),
                cy + inner * math.sin(base - half * 0.72),
                cx + outer * math.cos(base - half * 0.28),
                cy + outer * math.sin(base - half * 0.28),
                cx + outer * math.cos(base + half * 0.28),
                cy + outer * math.sin(base + half * 0.28),
                cx + inner * math.cos(base + half * 0.72),
                cy + inner * math.sin(base + half * 0.72),
            ))
        self.configure(bg=self.backdrop)
        self.create_polygon(points, fill="#2A2A2A", outline="#2A2A2A")
        self.create_oval(cx - 4.2, cy - 4.2, cx + 4.2, cy + 4.2, fill=self.backdrop, outline=self.backdrop)
        self.create_oval(cx - 2.1, cy - 2.1, cx + 2.1, cy + 2.1, fill="#2A2A2A", outline="#2A2A2A")


class SpeakerButton(tk.Canvas):
    SIZE = 28

    def __init__(self, parent, command=None, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(
            parent,
            width=self.SIZE,
            height=self.SIZE,
            highlightthickness=0,
            bd=0,
            bg=colors["canvas_bg"],
            cursor="hand2",
            **kwargs,
        )
        self.command = command
        self.theme = colors
        self.bind("<Button-1>", self.click)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["canvas_bg"])
        self.draw()

    def click(self, _event=None):
        if self.command:
            self.command()

    def draw(self):
        self.delete("all")
        ink = self.theme["fg"]
        self.create_rectangle(5, 11, 9, 17, fill=ink, outline=ink)
        self.create_polygon(9, 11, 16, 6, 16, 22, 9, 17, fill=ink, outline=ink)
        self.create_arc(14, 8, 22, 20, start=-60, extent=120, style="arc", outline=ink, width=2)
        self.create_arc(16, 5, 26, 23, start=-60, extent=120, style="arc", outline=ink, width=2)


class TimerFormatToggle(tk.Canvas):
    WIDTH = 72
    HEIGHT = 36

    def __init__(self, parent, command=None, mode=TIMER_FORMAT_CLOCK, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=self.WIDTH, height=self.HEIGHT, highlightthickness=0, bg=colors["canvas_bg"], cursor="hand2", **kwargs)
        self.command = command
        self.mode = normalize_timer_format(mode)
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["canvas_bg"])
        self.draw()

    def draw(self):
        self.delete("all")
        if self.mode == TIMER_FORMAT_CLOCK:
            color, text = "#1E5AA8", TIMER_FORMAT_CLOCK
        else:
            color, text = "#5A5A5A", TIMER_FORMAT_PLAIN
        self.create_polygon(_round_rect_points(2, 2, self.WIDTH - 2, self.HEIGHT - 2, 17), smooth=True, fill=color, outline=self.theme["border"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text=text, fill="white", font=("Segoe UI", 12, "bold"))

    def toggle(self, _event=None):
        self.mode = TIMER_FORMAT_PLAIN if self.mode == TIMER_FORMAT_CLOCK else TIMER_FORMAT_CLOCK
        self.draw()
        if self.command:
            self.command(self.mode)


class CountToggle(tk.Canvas):
    WIDTH = 118
    HEIGHT = 36

    def __init__(self, parent, command=None, direction="up", theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=self.WIDTH, height=self.HEIGHT, highlightthickness=0, bg=colors["canvas_bg"], cursor="hand2", **kwargs)
        self.command = command
        self.direction = "down" if direction == "down" else "up"
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["canvas_bg"])
        self.draw()

    def draw(self):
        self.delete("all")
        if self.direction == "up":
            color, text = "#1B7A3A", "count up"
        else:
            color, text = "#DC143C", "count down"
        self.create_polygon(_round_rect_points(2, 2, self.WIDTH - 2, self.HEIGHT - 2, 17), smooth=True, fill=color, outline=self.theme["border"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text=text, fill="white", font=("Segoe UI", 11, "bold"))

    def toggle(self, _event=None):
        self.direction = "down" if self.direction == "up" else "up"
        self.draw()
        if self.command:
            self.command(self.direction)


class TextStyleToggle(tk.Canvas):
    WIDTH = 148
    HEIGHT = 36

    def __init__(self, parent, command=None, mode=TEXT_STYLE_NOTEPAD, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=self.WIDTH, height=self.HEIGHT, highlightthickness=0, bg=colors["canvas_bg"], cursor="hand2", **kwargs)
        self.command = command
        self.mode = normalize_text_style(mode)
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["canvas_bg"])
        self.draw()

    def draw(self):
        self.delete("all")
        if self.mode == TEXT_STYLE_PP:
            color, text = "#993300", "Puzzle Pirates"
        else:
            color, text = "#5A5A5A", "Notepad"
        self.create_polygon(_round_rect_points(2, 2, self.WIDTH - 2, self.HEIGHT - 2, 17), smooth=True, fill=color, outline=self.theme["border"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text=text, fill="white", font=("Segoe UI", 11, "bold"))

    def toggle(self, _event=None):
        self.mode = TEXT_STYLE_NOTEPAD if self.mode == TEXT_STYLE_PP else TEXT_STYLE_PP
        self.draw()
        if self.command:
            self.command(self.mode)


class TextSpacingToggle(tk.Canvas):
    WIDTH = 148
    HEIGHT = 36
    MODES = (TEXT_SPACING_PP, TEXT_SPACING_NOTEPAD, TEXT_SPACING_NONE)

    def __init__(self, parent, command=None, mode=TEXT_SPACING_PP, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=self.WIDTH, height=self.HEIGHT, highlightthickness=0, bg=colors["canvas_bg"], cursor="hand2", **kwargs)
        self.command = command
        self.mode = normalize_text_spacing(mode)
        self.modes = self.MODES
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["canvas_bg"])
        self.draw()

    def set_text_style(self, style):
        self.modes = self.MODES
        if self.mode == TEXT_SPACING_NOTEPAD:
            self.mode = spacing_for_text_style(style, self.mode)
        self.draw()

    def set_mode(self, mode):
        self.mode = normalize_text_spacing(mode)
        self.draw()

    def draw(self):
        self.delete("all")
        if self.mode == TEXT_SPACING_NOTEPAD:
            color, text = "#5A5A5A", "notepad"
        elif self.mode == TEXT_SPACING_NONE:
            color, text = "#333333", "none"
        else:
            color, text = "#993300", "Puzzle Pirates"
        self.create_polygon(_round_rect_points(2, 2, self.WIDTH - 2, self.HEIGHT - 2, 17), smooth=True, fill=color, outline=self.theme["border"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text=text, fill="white", font=("Segoe UI", 11, "bold"))

    def toggle(self, _event=None):
        index = self.modes.index(self.mode) if self.mode in self.modes else 0
        self.mode = self.modes[(index + 1) % len(self.modes)]
        self.draw()
        if self.command:
            self.command(self.mode)


class NamesAlignToggle(tk.Canvas):
    WIDTH = 118
    HEIGHT = 36

    def __init__(self, parent, command=None, align=NAMES_ALIGN_LEFT, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=self.WIDTH, height=self.HEIGHT, highlightthickness=0, bg=colors["canvas_bg"], cursor="hand2", **kwargs)
        self.command = command
        self.align = normalize_names_align(align)
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["canvas_bg"])
        self.draw()

    def set_align(self, align):
        self.align = normalize_names_align(align)
        self.draw()

    def draw(self):
        self.delete("all")
        if self.align == NAMES_ALIGN_RIGHT:
            color, text = "#1E5AA8", "right"
        else:
            color, text = "#1B7A3A", "left"
        self.create_polygon(_round_rect_points(2, 2, self.WIDTH - 2, self.HEIGHT - 2, 17), smooth=True, fill=color, outline=self.theme["border"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text=text, fill="white", font=("Segoe UI", 12, "bold"))

    def toggle(self, _event=None):
        self.align = NAMES_ALIGN_RIGHT if self.align == NAMES_ALIGN_LEFT else NAMES_ALIGN_LEFT
        self.draw()
        if self.command:
            self.command(self.align)


class CompactNamesAlignToggle(tk.Canvas):
    WIDTH = 26
    HEIGHT = 22

    def __init__(self, parent, command=None, align=NAMES_ALIGN_LEFT, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=self.WIDTH, height=self.HEIGHT, highlightthickness=0, bg=colors["bg"], cursor="hand2", **kwargs)
        self.command = command
        self.align = normalize_names_align(align)
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["bg"])
        self.draw()

    def set_align(self, align):
        self.align = normalize_names_align(align)
        self.draw()

    def draw(self):
        self.delete("all")
        colors = self.theme
        text = "R" if self.align == NAMES_ALIGN_RIGHT else "L"
        self.create_rectangle(0, 0, self.WIDTH - 1, self.HEIGHT - 1, outline="#555555", width=1, fill=colors["bg"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text=text, fill=colors["fg"], font=("Segoe UI", 9))

    def toggle(self, _event=None):
        self.align = NAMES_ALIGN_RIGHT if self.align == NAMES_ALIGN_LEFT else NAMES_ALIGN_LEFT
        self.draw()
        if self.command:
            self.command(self.align)


class CompactTextSpacingToggle(tk.Canvas):
    WIDTH = 38
    HEIGHT = 22
    MODES = (TEXT_SPACING_PP, TEXT_SPACING_NOTEPAD, TEXT_SPACING_NONE)

    def __init__(self, parent, command=None, mode=TEXT_SPACING_PP, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=self.WIDTH, height=self.HEIGHT, highlightthickness=0, bg=colors["bg"], cursor="hand2", **kwargs)
        self.command = command
        self.mode = normalize_text_spacing(mode)
        self.pp_font = False
        self.modes = self.MODES
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["bg"])
        self.draw()

    def set_text_style(self, style):
        self.pp_font = normalize_text_style(style) == TEXT_STYLE_PP
        if self.pp_font:
            self.modes = (TEXT_SPACING_PP, TEXT_SPACING_NONE)
            if self.mode not in self.modes:
                self.mode = TEXT_SPACING_PP
        else:
            self.modes = self.MODES
        self.draw()

    def set_mode(self, mode):
        self.mode = normalize_text_spacing(mode)
        if self.pp_font and self.mode not in self.modes:
            self.mode = TEXT_SPACING_PP
        self.draw()

    def draw(self):
        self.delete("all")
        colors = self.theme
        if self.pp_font:
            text = "off" if self.mode == TEXT_SPACING_NONE else "on"
        elif self.mode == TEXT_SPACING_NOTEPAD:
            text = "note"
        elif self.mode == TEXT_SPACING_NONE:
            text = "off"
        else:
            text = "PP"
        self.create_rectangle(0, 0, self.WIDTH - 1, self.HEIGHT - 1, outline="#555555", width=1, fill=colors["chip_bg"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text=text, fill=colors["fg"], font=("Segoe UI", 9))

    def toggle(self, _event=None):
        index = self.modes.index(self.mode) if self.mode in self.modes else 0
        self.mode = self.modes[(index + 1) % len(self.modes)]
        self.draw()
        if self.command:
            self.command(self.mode)


class CompactSplitToggle(tk.Canvas):
    WIDTH = 44
    HEIGHT = 22

    def __init__(self, parent, command=None, value=True, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(
            parent,
            width=self.WIDTH,
            height=self.HEIGHT,
            highlightthickness=0,
            bg=colors["bg"],
            cursor="hand2",
            **kwargs,
        )
        self.command = command
        self.value = bool(value)
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["bg"])
        self.draw()

    def set_value(self, value):
        self.value = bool(value)
        self.draw()

    def draw(self):
        self.delete("all")
        colors = self.theme
        text = "split" if self.value else "no split"
        self.create_rectangle(0, 0, self.WIDTH - 1, self.HEIGHT - 1, outline="#555555", width=1, fill=colors["chip_bg"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text=text, fill=colors["fg"], font=("Segoe UI", 9))

    def toggle(self, _event=None):
        self.value = not self.value
        self.draw()
        if self.command:
            self.command(self.value)


class CompactAddNaButton(tk.Canvas):
    WIDTH = 74
    HEIGHT = 22

    def __init__(self, parent, command=None, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(
            parent,
            width=self.WIDTH,
            height=self.HEIGHT,
            highlightthickness=0,
            bg=colors["bg"],
            cursor="hand2",
            **kwargs,
        )
        self.command = command
        self.theme = colors
        self.bind("<Button-1>", self.click)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["bg"])
        self.draw()

    def draw(self):
        self.delete("all")
        colors = self.theme
        self.create_rectangle(0, 0, self.WIDTH - 1, self.HEIGHT - 1, outline="#555555", width=1, fill=colors["chip_bg"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text="Add NA tab", fill=colors["fg"], font=("Segoe UI", 9))

    def click(self, _event=None):
        if self.command:
            self.command()


class YesNoToggle(tk.Canvas):
    WIDTH = 92
    HEIGHT = 36

    def __init__(self, parent, command=None, value=True, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=self.WIDTH, height=self.HEIGHT, highlightthickness=0, bg=colors["canvas_bg"], cursor="hand2", **kwargs)
        self.command = command
        self.value = bool(value)
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["canvas_bg"])
        self.draw()

    def draw(self):
        self.delete("all")
        color, text = ("#1B7A3A", "yes") if self.value else ("#DC143C", "no")
        self.create_polygon(_round_rect_points(2, 2, self.WIDTH - 2, self.HEIGHT - 2, 17), smooth=True, fill=color, outline=self.theme["border"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text=text, fill="white", font=("Segoe UI", 12, "bold"))

    def toggle(self, _event=None):
        self.value = not self.value
        self.draw()
        if self.command:
            self.command(self.value)


class ShowHideToggle(tk.Canvas):
    WIDTH = 92
    HEIGHT = 36

    def __init__(self, parent, command=None, value=True, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=self.WIDTH, height=self.HEIGHT, highlightthickness=0, bg=colors["canvas_bg"], cursor="hand2", **kwargs)
        self.command = command
        self.value = bool(value)
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["canvas_bg"])
        self.draw()

    def draw(self):
        self.delete("all")
        color, text = ("#1B7A3A", "show") if self.value else ("#DC143C", "hide")
        self.create_polygon(_round_rect_points(2, 2, self.WIDTH - 2, self.HEIGHT - 2, 17), smooth=True, fill=color, outline=self.theme["border"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text=text, fill="white", font=("Segoe UI", 12, "bold"))

    def toggle(self, _event=None):
        self.value = not self.value
        self.draw()
        if self.command:
            self.command(self.value)


class DnavDisplayToggle(tk.Canvas):
    WIDTH = 132
    HEIGHT = 36
    MODES = (DNAV_DISPLAY_SHOW, DNAV_DISPLAY_GREEN, DNAV_DISPLAY_HIDE)

    def __init__(self, parent, command=None, mode=DNAV_DISPLAY_SHOW, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=self.WIDTH, height=self.HEIGHT, highlightthickness=0, bg=colors["canvas_bg"], cursor="hand2", **kwargs)
        self.command = command
        self.mode = normalize_dnav_display(mode)
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["canvas_bg"])
        self.draw()

    def draw(self):
        self.delete("all")
        if self.mode == DNAV_DISPLAY_GREEN:
            color, text, ink = DNAV_GREEN, DNAV_DISPLAY_GREEN, "black"
        elif self.mode == DNAV_DISPLAY_HIDE:
            color, text, ink = "#DC143C", DNAV_DISPLAY_HIDE, "white"
        else:
            color, text, ink = TIMER_BG, DNAV_DISPLAY_SHOW, "black"
        self.create_polygon(_round_rect_points(2, 2, self.WIDTH - 2, self.HEIGHT - 2, 17), smooth=True, fill=color, outline=self.theme["border"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text=text, fill=ink, font=("Segoe UI", 11, "bold"))

    def toggle(self, _event=None):
        index = self.MODES.index(self.mode) if self.mode in self.MODES else 0
        self.mode = self.MODES[(index + 1) % len(self.MODES)]
        self.draw()
        if self.command:
            self.command(self.mode)


class OceanToggle(tk.Canvas):
    WIDTH = 118
    HEIGHT = 36
    MODES = OCEANS

    def __init__(self, parent, command=None, ocean="Emerald", theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=self.WIDTH, height=self.HEIGHT, highlightthickness=0, bg=colors["canvas_bg"], cursor="hand2", **kwargs)
        self.command = command
        self.ocean = normalize_ocean(ocean)
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["canvas_bg"])
        self.draw()

    def set_ocean(self, ocean):
        self.ocean = normalize_ocean(ocean)
        self.draw()

    def draw(self):
        self.delete("all")
        self.create_polygon(_round_rect_points(2, 2, self.WIDTH - 2, self.HEIGHT - 2, 17), smooth=True, fill="#1E5AA8", outline=self.theme["border"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text=self.ocean, fill="white", font=("Segoe UI", 12, "bold"))

    def toggle(self, _event=None):
        index = self.MODES.index(self.ocean) if self.ocean in self.MODES else 0
        self.ocean = self.MODES[(index + 1) % len(self.MODES)]
        self.draw()
        if self.command:
            self.command(self.ocean)


class SheetFormatToggle(tk.Canvas):
    WIDTH = 176
    HEIGHT = 36

    def __init__(self, parent, command=None, mode=SHEET_FORMAT_BOTH, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=self.WIDTH, height=self.HEIGHT, highlightthickness=0, bg=colors["canvas_bg"], cursor="hand2", **kwargs)
        self.command = command
        self.mode = normalize_sheet_format(mode)
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["canvas_bg"])
        self.draw()

    def set_mode(self, mode):
        self.mode = normalize_sheet_format(mode)
        self.draw()

    def draw(self):
        self.delete("all")
        if self.mode == SHEET_FORMAT_NUMBER:
            color, text = "#5A5A5A", "number"
        else:
            color, text = "#1E5AA8", "number + [bracket]"
        self.create_polygon(_round_rect_points(2, 2, self.WIDTH - 2, self.HEIGHT - 2, 17), smooth=True, fill=color, outline=self.theme["border"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text=text, fill="white", font=("Segoe UI", 11, "bold"))

    def toggle(self, _event=None):
        self.mode = SHEET_FORMAT_NUMBER if self.mode == SHEET_FORMAT_BOTH else SHEET_FORMAT_BOTH
        self.draw()
        if self.command:
            self.command(self.mode)


class HistoryFileToggle(tk.Canvas):
    WIDTH = 92
    HEIGHT = 36
    MODES = HISTORY_FILE_TYPES

    def __init__(self, parent, command=None, mode="txt", theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=self.WIDTH, height=self.HEIGHT, highlightthickness=0, bg=colors["canvas_bg"], cursor="hand2", **kwargs)
        self.command = command
        self.mode = normalize_history_file_type(mode)
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["canvas_bg"])
        self.draw()

    def set_mode(self, mode):
        self.mode = normalize_history_file_type(mode)
        self.draw()

    def draw(self):
        self.delete("all")
        self.create_polygon(_round_rect_points(2, 2, self.WIDTH - 2, self.HEIGHT - 2, 17), smooth=True, fill="#1E5AA8", outline=self.theme["border"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text="." + self.mode, fill="white", font=("Segoe UI", 12, "bold"))

    def toggle(self, _event=None):
        index = self.MODES.index(self.mode) if self.mode in self.MODES else 0
        self.mode = self.MODES[(index + 1) % len(self.MODES)]
        self.draw()
        if self.command:
            self.command(self.mode)


class TimerVisibilityToggle(tk.Canvas):
    WIDTH = 148
    HEIGHT = 36
    MODES = (TIMER_VIS_SHOW, TIMER_VIS_HOVER, TIMER_VIS_HIDE)

    def __init__(self, parent, command=None, mode=TIMER_VIS_SHOW, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=self.WIDTH, height=self.HEIGHT, highlightthickness=0, bg=colors["canvas_bg"], cursor="hand2", **kwargs)
        self.command = command
        self.mode = normalize_timer_visibility(mode)
        self.theme = colors
        self.bind("<Button-1>", self.toggle)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["canvas_bg"])
        self.draw()

    def set_mode(self, mode):
        self.mode = normalize_timer_visibility(mode)
        self.draw()

    def draw(self):
        self.delete("all")
        if self.mode == TIMER_VIS_HIDE:
            color, text = "#DC143C", "hide"
        elif self.mode == TIMER_VIS_HOVER:
            color, text = "#1E5AA8", "mouse over"
        else:
            color, text = "#1B7A3A", "show"
        self.create_polygon(_round_rect_points(2, 2, self.WIDTH - 2, self.HEIGHT - 2, 17), smooth=True, fill=color, outline=self.theme["border"])
        self.create_text(self.WIDTH // 2, self.HEIGHT // 2, text=text, fill="white", font=("Segoe UI", 11, "bold"))

    def toggle(self, _event=None):
        index = self.MODES.index(self.mode) if self.mode in self.MODES else 0
        self.mode = self.MODES[(index + 1) % len(self.MODES)]
        self.draw()
        if self.command:
            self.command(self.mode)


class ColumnOrderStrip(tk.Frame):
    HEIGHT = 36
    CHIP_PADX = 8
    CHIP_PADY = 4
    CHIP_GAP = 3
    ANIM_STEP = 0.28

    def __init__(self, parent, order=None, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, bg=colors["bg"], height=self.HEIGHT, **kwargs)
        self.pack_propagate(False)
        self.grid_propagate(False)
        self.theme = colors
        self.order = normalize_column_order(order)
        self.items = {}
        self.drag_key = None
        self.grab_offset = 0
        self._anim_job = None
        self._build_chips()

    def _build_chips(self):
        for child in list(self.winfo_children()):
            child.destroy()
        self.items = {}
        colors = self.theme
        for key in self.order:
            chip = tk.Label(
                self,
                text=COLUMN_LABELS.get(key, key),
                bg=colors["tab_bg"],
                fg=colors["tab_fg"],
                padx=self.CHIP_PADX,
                pady=self.CHIP_PADY,
                font=("Segoe UI", 9),
                cursor="hand2",
            )
            chip.bind("<ButtonPress-1>", lambda e, k=key: self._on_press(e, k))
            chip.bind("<B1-Motion>", self._on_drag)
            chip.bind("<ButtonRelease-1>", self._on_release)
            self.items[key] = {"widget": chip, "w": 1, "x": 0, "target": 0}
        self._relayout()

    def _measure(self):
        self.update_idletasks()
        for item in self.items.values():
            item["w"] = max(item["widget"].winfo_reqwidth(), 1)

    def _slot_xs(self):
        xs = {}
        x = 0
        for key in self.order:
            xs[key] = x
            x += self.items[key]["w"] + self.CHIP_GAP
        return xs

    def _place(self, key, x, raise_chip=False):
        item = self.items[key]
        item["x"] = x
        item["widget"].place(x=x, y=0, height=self.HEIGHT)
        if raise_chip:
            item["widget"].lift()

    def _relayout(self):
        self._measure()
        xs = self._slot_xs()
        for key, x in xs.items():
            self.items[key]["target"] = x
            self._place(key, x)

    def _style_chip(self, key, active):
        colors = self.theme
        self.items[key]["widget"].configure(bg=colors["tab_active_bg"] if active else colors["tab_bg"])

    def _on_press(self, event, key):
        self._measure()
        self.drag_key = key
        self.grab_offset = event.x
        self._style_chip(key, True)
        self.items[key]["widget"].lift()

    def _index_for_center(self, center_x):
        xs = self._slot_xs()
        best = 0
        best_dist = None
        for i, key in enumerate(self.order):
            slot_center = xs[key] + self.items[key]["w"] / 2
            dist = abs(center_x - slot_center)
            if best_dist is None or dist < best_dist:
                best_dist = dist
                best = i
        return best

    def _on_drag(self, event):
        if self.drag_key is None:
            return
        item = self.items[self.drag_key]
        parent_x = event.x_root - self.winfo_rootx()
        new_x = parent_x - self.grab_offset
        max_x = max(sum(self.items[k]["w"] for k in self.order) + self.CHIP_GAP * (len(self.order) - 1) - item["w"], 0)
        new_x = max(0, min(new_x, max_x))
        self._place(self.drag_key, new_x, raise_chip=True)
        center = new_x + item["w"] / 2
        target = self._index_for_center(center)
        current = self.order.index(self.drag_key)
        if target != current:
            self.order.pop(current)
            self.order.insert(target, self.drag_key)
            xs = self._slot_xs()
            for key in self.order:
                if key != self.drag_key:
                    self.items[key]["target"] = xs[key]
            self._start_anim()

    def _on_release(self, _event=None):
        if self.drag_key is None:
            return
        key = self.drag_key
        self.drag_key = None
        self._style_chip(key, False)
        xs = self._slot_xs()
        for item_key in self.order:
            self.items[item_key]["target"] = xs[item_key]
        self._start_anim()

    def _start_anim(self):
        if self._anim_job is not None:
            try:
                self.after_cancel(self._anim_job)
            except Exception:
                pass
            self._anim_job = None
        self._tick_anim()

    def _tick_anim(self):
        moving = False
        for key, item in self.items.items():
            if key == self.drag_key:
                continue
            current = item["x"]
            target = item["target"]
            if abs(current - target) < 0.6:
                if current != target:
                    self._place(key, target)
                continue
            nxt = current + (target - current) * self.ANIM_STEP
            self._place(key, nxt)
            moving = True
        if self.drag_key is not None:
            self.items[self.drag_key]["widget"].lift()
        if moving:
            self._anim_job = self.after(16, self._tick_anim)
        else:
            self._anim_job = None


class WarningIcon(tk.Canvas):
    def __init__(self, parent, theme=None, **kwargs):
        colors = theme or THEMES["dark"]
        super().__init__(parent, width=22, height=22, highlightthickness=0, bg=colors["bg"], **kwargs)
        self.theme = colors
        self.active = False
        self.tooltip = None
        self.bind("<Enter>", self.show_tooltip)
        self.bind("<Leave>", self.hide_tooltip)
        self.draw()

    def set_theme(self, theme):
        self.theme = theme
        self.configure(bg=theme["bg"])
        self.draw()

    def set_active(self, active):
        active = bool(active)
        if active == self.active:
            return
        self.active = active
        self.draw()

    def draw(self):
        self.delete("all")
        fill = "#E53935" if self.active else "#8A8A8A"
        self.create_polygon(11, 2, 21, 20, 1, 20, fill=fill, outline=fill)
        self.create_text(11, 13, text="!", fill="white", font=("Segoe UI", 10, "bold"))

    def show_tooltip(self, _event=None):
        self.hide_tooltip()
        self.tooltip = tk.Toplevel(self)
        self.tooltip.wm_overrideredirect(True)
        self.tooltip.wm_attributes("-topmost", True)
        label = tk.Label(
            self.tooltip,
            text="text longer than 240 characters cannot be pasted in Puzzle Pirates",
            bg="#222222",
            fg="#FFFFFF",
            relief="solid",
            borderwidth=1,
            padx=WARNING_TOOLTIP_PADX,
            pady=WARNING_TOOLTIP_PADY,
            font=("Segoe UI", 9),
            wraplength=WARNING_TOOLTIP_WRAP,
            justify="left",
        )
        label.pack()
        self.update_idletasks()
        self.tooltip.wm_geometry(f"+{self.winfo_rootx() + 16}+{self.winfo_rooty() + 24}")

    def hide_tooltip(self, _event=None):
        if self.tooltip is not None:
            self.tooltip.destroy()
            self.tooltip = None


def _png_bytes(width, height, rgba):
    stride = width * 4

    def chunk(tag, data):
        crc = zlib.crc32(tag + data) & 0xFFFFFFFF
        return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", crc)

    raw = bytearray()
    for y in range(height):
        raw.append(0)
        start = y * stride
        raw.extend(rgba[start:start + stride])
    ihdr = struct.pack(">IIBBBBB", width, height, 8, 6, 0, 0, 0)
    return (
        b"\x89PNG\r\n\x1a\n"
        + chunk(b"IHDR", ihdr)
        + chunk(b"IDAT", zlib.compress(bytes(raw), 9))
        + chunk(b"IEND", b"")
    )


def _photo_from_rgba(width, height, rgba):
    encoded = base64.b64encode(_png_bytes(width, height, rgba)).decode("ascii")
    return tk.PhotoImage(data=encoded)


def _scrim_buffer(width, height, alpha):
    buf = bytearray(width * height * 4)
    for index in range(3, len(buf), 4):
        buf[index] = alpha
    return buf


def _blend_pixel(buf, index, sr, sg, sb, sa):
    if sa <= 0:
        return
    dr = buf[index] / 255.0
    dg = buf[index + 1] / 255.0
    db = buf[index + 2] / 255.0
    da = buf[index + 3] / 255.0
    out_a = sa + da * (1.0 - sa)
    if out_a <= 0:
        return
    inv = 1.0 - sa
    buf[index] = int(round((sr * sa + dr * da * inv) / out_a * 255))
    buf[index + 1] = int(round((sg * sa + dg * da * inv) / out_a * 255))
    buf[index + 2] = int(round((sb * sa + db * da * inv) / out_a * 255))
    buf[index + 3] = int(round(out_a * 255))


def _cover_rounded_bar(px, py, cx, cy, half_w, half_h, radius):
    qx = abs(px - cx) - (half_w - radius)
    qy = abs(py - cy) - (half_h - radius)
    ax = qx if qx > 0.0 else 0.0
    ay = qy if qy > 0.0 else 0.0
    inside = qx if qx > qy else qy
    if inside > 0.0:
        inside = 0.0
    cover = 0.5 - ((ax * ax + ay * ay) ** 0.5 + inside - radius)
    if cover <= 0.0:
        return 0.0
    if cover >= 1.0:
        return 1.0
    return cover


def _cover_pause_bars(px, py):
    half_w = PAUSE_BAR_WIDTH / 2
    half_h = PAUSE_BAR_HEIGHT / 2
    offset = (PAUSE_BAR_WIDTH + PAUSE_BAR_GAP) / 2
    cy = TIMER_H / 2
    cx = TIMER_W / 2
    cover = _cover_rounded_bar(px, py, cx - offset, cy, half_w, half_h, half_w)
    other = _cover_rounded_bar(px, py, cx + offset, cy, half_w, half_h, half_w)
    return cover if cover > other else other


def _cover_triangle(px, py, verts):
    (ax, ay), (bx, by), (cx, cy) = verts

    def side(x1, y1, x2, y2):
        return (x2 - x1) * (py - y1) - (y2 - y1) * (px - x1)

    s0 = side(ax, ay, bx, by)
    s1 = side(bx, by, cx, cy)
    s2 = side(cx, cy, ax, ay)
    area = (bx - ax) * (cy - ay) - (cx - ax) * (by - ay)
    if area < 0:
        s0, s1, s2 = -s0, -s1, -s2
    inside = s0 >= 0 and s1 >= 0 and s2 >= 0

    def seg(x1, y1, x2, y2):
        dx = x2 - x1
        dy = y2 - y1
        len2 = dx * dx + dy * dy
        if len2 == 0:
            return ((px - x1) ** 2 + (py - y1) ** 2) ** 0.5
        t = ((px - x1) * dx + (py - y1) * dy) / len2
        if t < 0.0:
            t = 0.0
        elif t > 1.0:
            t = 1.0
        qx = x1 + t * dx
        qy = y1 + t * dy
        return ((px - qx) ** 2 + (py - qy) ** 2) ** 0.5

    dist = min(seg(ax, ay, bx, by), seg(bx, by, cx, cy), seg(cx, cy, ax, ay))
    cover = dist + 0.5 if inside else 0.5 - dist
    if cover <= 0.0:
        return 0.0
    if cover >= 1.0:
        return 1.0
    return cover


def _play_triangle_verts():
    cx = TIMER_W / 2 + 2
    cy = TIMER_H / 2
    height = 52
    width = 46
    left = cx - width * 0.34
    return (
        (left, cy - height / 2),
        (left, cy + height / 2),
        (cx + width * 0.62, cy),
    )


def _stamp_symbol(buf, width, height, cover_at, color):
    sr, sg, sb, sa = color
    sr /= 255.0
    sg /= 255.0
    sb /= 255.0
    base_a = sa / 255.0
    for y in range(height):
        py = y + 0.5
        row = y * width
        for x in range(width):
            cover = cover_at(x + 0.5, py)
            if cover <= 0:
                continue
            _blend_pixel(buf, (row + x) * 4, sr, sg, sb, base_a * cover)


def timer_pause_overlay_photo(kind):
    buf = _scrim_buffer(TIMER_W, TIMER_H, PAUSE_SCRIM_ALPHA)
    if kind == "play":
        verts = _play_triangle_verts()

        def cover_at(px, py, verts=verts):
            return _cover_triangle(px, py, verts)
    else:
        cover_at = _cover_pause_bars
    _stamp_symbol(buf, TIMER_W, TIMER_H, cover_at, PAUSE_SYMBOL_RGBA)
    return _photo_from_rgba(TIMER_W, TIMER_H, buf)


RUMBLE_ORANGE_PNG = """
iVBORw0KGgoAAAANSUhEUgAAAB4AAAAeCAMAAAAM7l6QAAAAAXNSR0IArs4c6QAAAARnQU1BAACx
jwv8YQUAAAFxUExURQAAAAcEAikcEE47JXBVOY9rR5pzTIZlREs2HgkGBDoqGKJ7VK2HZLKQcKiA
WKN4TjwrGWZKLreafy8iFH5dO3lqUTgmFjkoF2lTPpV4Wod0XEczHGxZLY19PpyKQ4NuQFRDJH9l
Sh0VEYx0OX1sMndjMlI8IpuCUXhdQm9PLkIvGZyBQUAuGYpkPpePiMW2qNLIwLOkjHdUMQMCAUQx
HodpNpaGe3RjUXZhRxQOC5p5PaKUfGJSQmNFJ0ArGZeCZjknGGhJKoptUaiKbXJdS5dtRKWDYWZO
KV1CJ4VeNn1ZNKByQ41jOlc6ImZNNVY/KgQDA0AyKEIyIiwmIl1JOl1FL5RoPXZLLygeGQcHBk5B
OGFOP41bOCIgH2dZT2hUREs9MDs2M3VoX2NNPVtNQD89OnxybYp7bjU0M3BYRG9bTVdNRyYmJhAQ
EFFPTYR/fKScloVyZYBrXG1lYAoKCmdiYHNzc19ZVjQ0NAABAAAAAH6fzLoAAAB7dFJOU///////
////////////////////////////////////////////////////////////////////////////
////////////////////////////////////////////////////////////////////////////
////AJPDqOoAAAAJcEhZcwAADsIAAA7CARUoSoAAAAAZdEVYdFNvZnR3YXJlAFBhaW50Lk5FVCA1
LjEuMTITAUd0AAAAuGVYSWZJSSoACAAAAAUAGgEFAAEAAABKAAAAGwEFAAEAAABSAAAAKAEDAAEA
AAACAAAAMQECABEAAABaAAAAaYcEAAEAAABsAAAAAAAAAPJ2AQDoAwAA8nYBAOgDAABQYWludC5O
RVQgNS4xLjEyAAADAACQBwAEAAAAMDIzMAGgAwABAAAAAQAAAAWgBAABAAAAlgAAAAAAAAACAAEA
AgAEAAAAUjk4AAIABwAEAAAAMDEwMAAAAACDfy8cctDT3wAAAoVJREFUOE9N0/tbmlAYB/BCRQoE
THaOhamFUIiXosjlhhvbWIC3WnOu3dqt3L3c2o2/fu9Retz3J3g/L+c5vBzmwlnmokS3JLPreSoW
T9B0Ms5Q81FpxguLcZbjUqkUx/FCXFyIyhFTaRZsiQQ6eCFNTetTzkigS0s3EBYxyi6nOEHKTGDC
FNEVJOdW8/nVQqGI166d8Hqa5tdwUQErldSipmzENnlaX5/yvJxk42Ulb6jFCkawvqhuiBxdZeAF
gCk9EZcVQ9FQrb61tVXfXpGN7BqbMGF7c+HOrhQXLUPFewRB642icXOTTUjyDvB+WkJ6U8W36vX6
3m0Ui4miYsSWeVpK78MgKWDbat3ZbmCy9VWmUjIKdzlgnYIJI0eSsHjv/gMtn8+XcpWyYhi7yxzv
VnURuOxINP0whQ7UkioiRjUMI41hcMAMMGObCRg3trSyXMwBWh4jssC+rhH2zCrNbzJWQVGMZtM6
KGuSyAquG0y45em+K7D4wCLJaRXPkhZFt90JHLJ4pmubVVdI4jIjl2XGs5o+I/dwxzcdsjWK8fQA
XEgkE1gLLN9DuBvEgkC3M3By9mOaTZwWBFq0TQ1LbST7fd10vHWY2uFR33PAq64rVBEK2m0Xdau7
uuM9OiSf5PjxgPikgeQJYoYScuz+08kXO3n2fODZjhkEvt/pdEzEvBi2PK9/dDI9Di9fnfbAdR06
AiQPh13QwevoOIThm7eNbM+2bQdaUKvVwt7g3ftjIhMOz85H0JCGDtv24Mns6VQjDj+c10aNj9ke
STb7qfH5y7Qecfj128Xl3mg8/j4ej0c/zq6i8jWH4dXZz4va5WXt1+8/sOUoM4Zrkr///YJh+A9F
QNKsTklFawAAAABJRU5ErkJggg==
"""


def rumble_orange_photo():
    return tk.PhotoImage(data="".join(RUMBLE_ORANGE_PNG.split()))


PLANK_SWABBIE_RECOLOR_PNG = """
iVBORw0KGgoAAAANSUhEUgAAABUAAAAVCAMAAACeyVWkAAAAAXNSR0IArs4c6QAAAARnQU1BAACx
jwv8YQUAAACWUExURQ0ODyo0Oz1LVkVWYiUuNAYHB2JudYyRkY6SkhcYGQYHCGVwdwkKCgcICAkK
C0tTWWFpbIaLjDY+Q0VLTUNJSz9FSUZLTTtDSDxCRmRqbTM8QicyOVlgYjxESERKTIWKikxVWmRs
bzQ8Qjg/REFHSj1GTD5HTIuPj0NKTE9WWU1UWFFaX0NNU3d9fkRMUE5WXH+GiQAAAGt6K1YAAAAy
dFJOU/////////////////////////////////////////////////////////////////8ADVCY
7wAAAAlwSFlzAAAOwAAADsABataJCQAAABl0RVh0U29mdHdhcmUAUGFpbnQuTkVUIDUuMS4xMhMB
R3QAAAC4ZVhJZklJKgAIAAAABQAaAQUAAQAAAEoAAAAbAQUAAQAAAFIAAAAoAQMAAQAAAAIAAAAx
AQIAEQAAAFoAAABphwQAAQAAAGwAAAAAAAAAv3YBAOgDAAC/dgEA6AMAAFBhaW50Lk5FVCA1LjEu
MTIAAAMAAJAHAAQAAAAwMjMwAaADAAEAAAABAAAABaAEAAEAAACWAAAAAAAAAAIAAQACAAQAAABS
OTgAAgAHAAQAAAAwMTAwAAAAAAmHtIE4jHQjAAAA3klEQVQoU1WR11bDMBBEZY1jr1PBRaRBKKmQ
QPT/P8cWpc2DtLpnzmq0ctHkMg+fXU+65rgo17PSHlCURFQWQHWhfQwYmQYYGh0BCYmAsdBcnZMn
g+LOmYrzuW7aSaLsjs6hIOpCaF8SpALOZeDbp810Nk+QSmTOy1WL5etbu+KifucF3lmAjzaE7vNr
HWqhMC/RJoia9Vaot75EO2b7w/cPl9JXM7BCsz+etJIMmpdV//7pbnnT226yt7H5nIDozFahYzzM
DCOb5JCnfZ0v+mm+sbr7i54ApbLf/VuM/6mpHj1q6pY+AAAAAElFTkSuQmCC
"""


def plank_swabbie_recolor_photo():
    return tk.PhotoImage(data="".join(PLANK_SWABBIE_RECOLOR_PNG.split()))


def plank_button_border_photo(img, radius=PLANK_BUTTON_BORDER, color=PLANK_ORANGE):
    width = img.width()
    height = img.height()
    ring = tk.PhotoImage(width=width + radius * 2, height=height + radius * 2)
    opaque = [
        [not img.transparency_get(x, y) for x in range(width)]
        for y in range(height)
    ]
    limit = radius * radius
    for y in range(ring.height()):
        for x in range(ring.width()):
            sx = x - radius
            sy = y - radius
            if 0 <= sx < width and 0 <= sy < height and opaque[sy][sx]:
                continue
            near = False
            for oy in range(max(0, sy - radius), min(height, sy + radius + 1)):
                for ox in range(max(0, sx - radius), min(width, sx + radius + 1)):
                    if opaque[oy][ox] and (ox - sx) * (ox - sx) + (oy - sy) * (oy - sy) <= limit:
                        near = True
                        break
                if near:
                    break
            if near:
                ring.put(color, (x, y))
    return ring


DNAV_MOON_PNG = """
iVBORw0KGgoAAAANSUhEUgAAABoAAAAaCAMAAACelLz8AAAAAXNSR0IArs4c6QAAAARnQU1BAACx
jwv8YQUAAAByUExURUJMWzZAUT9KXUtVZlljc32Fk4aNmkhSY3h/i4yRnoeLlXp9iGZpdGBibkdR
ZFtjc5qcpYWHkVBTX0FEUjU4RzM2RUZRZI6SnIOFjzk8SS4xPysvPisuPSwvPn2BiyouPCotPC0w
PyksOysuPiwvPwAAAOW3MXsAAAAmdFJOU///////////////////////////////////////////
//////8Ap3qBvAAAAAlwSFlzAAAOwgAADsIBFShKgAAAABl0RVh0U29mdHdhcmUAUGFpbnQuTkVU
IDUuMS4xMhMBR3QAAAC4ZVhJZklJKgAIAAAABQAaAQUAAQAAAEoAAAAbAQUAAQAAAFIAAAAoAQMA
AQAAAAIAAAAxAQIAEQAAAFoAAABphwQAAQAAAGwAAAAAAAAA8nYBAOgDAADydgEA6AMAAFBhaW50
Lk5FVCA1LjEuMTIAAAMAAJAHAAQAAAAwMjMwAaADAAEAAAABAAAABaAEAAEAAACWAAAAAAAAAAIA
AQACAAQAAABSOTgAAgAHAAQAAAAwMTAwAAAAAIN/Lxxy0NPfAAAA8UlEQVQoU32S2Y7DIAxFyb5v
JGkWQ+PS4f9/cQw0GvVhfIVkcY+wDVjYP4ko+tp+oo2TNMvzLE3ij3Gjoqzqpu26tqmrsgheQP0w
TnJe1nWZ5TQOvTc9emz7cQIorRXAeezb40b99pQX3ggv+dzcOULFsEtEpeFFAq0Q5T5QPULleFyE
lHKIAuJ1jKVDcTWdBIxBh9AYgudUxYSSWgKlMRgQGkoNsk4Ipc0M1ALi26E3pabt3KRWiKxdQpnX
j18kpZY2EyLKu1Vr75AVotZrl0ccYhIybXDNM1dmHop7XuZTuK/kBoAbG9K/w+b1NaLW/gJUokY9
GX/nIQAAAABJRU5ErkJggg==
"""


def dnav_moon_photo():
    return tk.PhotoImage(data="".join(DNAV_MOON_PNG.split()))


def mode_toggle_scrim_photo():
    width = CompactModeToggle.WIDTH
    height = CompactModeToggle.HEIGHT
    return _photo_from_rgba(width, height, _scrim_buffer(width, height, PAUSE_SCRIM_ALPHA))


# YOHOHO_LOG_DEBUG start. This is only in the latest version.
# To remove it, delete this section and the two lines marked YOHOHO_LOG_DEBUG.
class YohohoLogDebug:
    def __init__(self, app):
        self.app = app
        self.lines = []
        win = tk.Toplevel(app.root)
        self.win = win
        win.title("Yohoho log debug")
        win.configure(bg="#1E1E1E")
        win.geometry("760x230")
        text = tk.Text(
            win,
            height=10,
            wrap="none",
            bg="#1E1E1E",
            fg="#E6E6E6",
            insertbackground="#E6E6E6",
            relief="flat",
            font=("Consolas", 9),
            state="disabled",
        )
        yscroll = tk.Scrollbar(win, orient="vertical", command=text.yview)
        xscroll = tk.Scrollbar(win, orient="horizontal", command=text.xview)
        text.configure(xscrollcommand=xscroll.set, yscrollcommand=yscroll.set)
        yscroll.pack(side="right", fill="y")
        xscroll.pack(side="bottom", fill="x")
        text.pack(side="left", fill="both", expand=True)
        self.text = text
        self._font = tkfont.Font(font=text.cget("font"))
        self._space_px = max(1, self._font.measure(" "))
        self._line_px = 0
        self._showing_placeholder = True
        win.protocol("WM_DELETE_WINDOW", self.close)
        self.refresh()
        app.root.after(50, self.place_beside_main)

    def place_beside_main(self):
        try:
            if not self.win.winfo_exists():
                return
            root = self.app.root
            x = root.winfo_rootx() + root.winfo_width() + 12
            y = root.winfo_rooty()
            self.win.geometry(f"+{x}+{y}")
            self.win.lift()
        except tk.TclError:
            pass

    def close(self):
        self.app._yohoho_log_debug = None
        try:
            self.win.destroy()
        except tk.TclError:
            pass

    def add_chunk(self, chunk):
        try:
            if not self.win.winfo_exists():
                return
        except tk.TclError:
            return
        added = []
        for raw in str(chunk or "").splitlines():
            line = raw.strip()
            if line:
                self.lines.append(line)
                added.append(line)
        if added:
            self.append_lines(added)

    def scrolled_to_bottom(self):
        try:
            _top, bottom = self.text.yview()
        except tk.TclError:
            return True
        return bottom >= 0.999

    def _sync_width(self, lines):
        grown = False
        for line in lines:
            px = self._font.measure(line)
            if px > self._line_px:
                self._line_px = px
                grown = True
        return grown

    def _padded(self, line):
        # Every line is padded to the widest line so the horizontal range
        # stays put while you scroll up and down.
        extra = self._line_px - self._font.measure(line)
        if extra <= 0:
            return line
        spaces = (extra + self._space_px - 1) // self._space_px
        return line + (" " * spaces)

    def _show_bottom_keeping_x(self, x_first):
        self.text.see("end")
        self.text.xview_moveto(x_first)

    def append_lines(self, added):
        follow = self.scrolled_to_bottom()
        try:
            x_first = self.text.xview()[0]
            y_first = self.text.yview()[0]
        except tk.TclError:
            x_first = 0
            y_first = 0
        grown = self._sync_width(added)
        block_lines = added
        self.text.configure(state="normal")
        if self._showing_placeholder or grown:
            self._showing_placeholder = False
            shown = "\n".join(self._padded(line) for line in self.lines)
            self.text.delete("1.0", "end")
            self.text.insert("1.0", shown)
            self.text.configure(state="disabled")
            if follow:
                self._show_bottom_keeping_x(x_first)
            else:
                self.text.yview_moveto(y_first)
                self.text.xview_moveto(x_first)
            return
        block = "\n".join(self._padded(line) for line in block_lines)
        self.text.insert("end", "\n" + block)
        self.text.configure(state="disabled")
        if follow:
            self._show_bottom_keeping_x(x_first)
        else:
            self.text.xview_moveto(x_first)

    def refresh(self):
        shown = "\n".join(self.lines) if self.lines else "No new log lines yet."
        self.text.configure(state="normal")
        self.text.delete("1.0", "end")
        self.text.insert("1.0", shown)
        self.text.configure(state="disabled")
        self.text.xview_moveto(0)
        self._showing_placeholder = not self.lines
        if self.lines:
            self.text.see("end")


def open_yohoho_log_debug(app):
    window = getattr(app, "_yohoho_log_debug", None)
    if window is not None:
        try:
            if window.win.winfo_exists():
                window.win.deiconify()
                window.win.lift()
                window.win.focus_force()
                return
        except tk.TclError:
            pass
    app._yohoho_log_debug = YohohoLogDebug(app)


def note_yohoho_log_debug(app, chunk):
    window = getattr(app, "_yohoho_log_debug", None)
    if window is not None:
        window.add_chunk(chunk)
# YOHOHO_LOG_DEBUG end.


class App:
    def __init__(self, root):
        self.root = root
        self.root.title("PP Timer and Counter")
        try:
            if getattr(sys, "frozen", False):
                self.root.iconbitmap(sys.executable)
                try:
                    import ctypes
                    ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("Haltime.CIAndLairCounter")
                except Exception:
                    pass
            else:
                icon_path = resource_path("EOmask.ico")
                if os.path.isfile(icon_path):
                    self.root.iconbitmap(icon_path)
        except tk.TclError:
            pass

        self.settings = load_settings()
        if not os.path.isfile(SETTINGS_FILE):
            save_settings(self.settings)
        if self.settings.get("run_on_startup"):
            set_run_on_startup(True)

        self.root.minsize(WINDOW_MIN_W, WINDOW_MIN_H)
        if self.settings.get("remember_window_size", False):
            width = self.settings.get("window_width", WINDOW_DEFAULT_W)
            height = self.settings.get("window_height", WINDOW_DEFAULT_H)
        else:
            width = WINDOW_DEFAULT_W
            height = WINDOW_DEFAULT_H
        self.root.geometry(f"{int(width)}x{int(height)}")

        self.watching = True
        self.watch_thread = None
        self.last_seen = None
        self.set_by_us = None
        self._border_seen = None
        self._paste_hook_thread = None
        self._paste_hook_thread_id = 0
        self._paste_hook_handle = None
        self._paste_hook_stop = True
        self._paste_hook_proc = None
        self._ctrl_v_stroke = False
        self._paste_advance_pending = False
        self._paste_advance_job = None
        self._paste_hook_done = False
        self.last_accepted_data = None
        self.last_accepted_at = 0
        self.chat_watching = True
        self.chat_thread = None
        self.chat_pos = {}
        self.yohoho_pos = {}
        self.last_rumble_trigger_at = 0
        self.ww_forage_start = TIMER_MAX_SECONDS
        self.ww_report_seconds = None
        self.baron_haul_active = False
        self.baron_haul_seconds = None
        self.baron_haul_pending = False
        self.standard_hold_value = None
        self.standard_hold_until = 0
        self.ww_standing = None
        self.ww_standing_total = None
        self.gather_start = 0
        self.chart_percent = None
        self.timer_running = False
        self.timer_started_at = None
        self.timer_kind = None
        self.timer_paused = False
        self.timer_paused_elapsed = 0.0
        self.timer_pause_hover = False
        self._plank_until = 0
        self._plank_jobs = []
        self._plank_gen = 0
        self._plank_sound_marker = None
        self._plank_button_armed = False
        self._timer_button_tip = None
        self._timer_button_tip_text = None
        self._pause_img = None
        self._play_img = None
        self.pointer_over_window = False
        self._timer_only_layout = False
        self._counter_window_size = None
        self.session_state = "running"
        self.entries = []
        self.dashed_names = set()
        self.deleted_stack = []
        self.last_data = None
        self.selected_tab = "latest"
        self.preview_tab = None
        self.tab_buttons = {}
        self.tab_menu = None
        self.waiting_box = None
        self.identical_tip = None
        self.settings_window = None
        self.name_convert_window = None
        self.na_buttons = []
        self.show_brackets = tk.BooleanVar(value=self.settings.get("show_brackets", DEFAULT_SETTINGS["show_brackets"]))
        self.show_cc = tk.BooleanVar(value=self.settings.get("show_cc", DEFAULT_SETTINGS["show_cc"]))
        self.show_avg = tk.BooleanVar(value=self.settings.get("show_avg", DEFAULT_SETTINGS["show_avg"]))

        self.build_ui()
        self.apply_theme()
        self.root.bind_all("<Key>", self._block_keys_outside_text)
        self.root.bind_all("<Button-1>", self._clear_focus_unless_text, add="+")
        self.root.bind("<Enter>", self.on_window_enter)
        self.root.bind("<Leave>", self.on_window_leave)
        self.make_buttons_mouse_only()
        self.apply_timer_only_mode()
        self.start_chat_watch()
        self.sync_paste_hook()
        self.tick_timer()
        self.root.after(0, self.maybe_show_startup_popup)

    def theme(self):
        return THEMES["dark"]

    def _block_keys_outside_text(self, event):
        try:
            cls = event.widget.winfo_class()
        except tk.TclError:
            return "break"
        if cls in TEXT_WIDGETS:
            return
        return "break"

    def _clear_focus_unless_text(self, event):
        try:
            widget = event.widget
            cls = widget.winfo_class()
        except tk.TclError:
            return
        if cls in TEXT_WIDGETS:
            return
        try:
            widget.winfo_toplevel().focus_set()
        except tk.TclError:
            pass

    def make_buttons_mouse_only(self, widget=None, allow_text=True):
        widget = widget or self.root
        try:
            cls = widget.winfo_class()
        except tk.TclError:
            cls = ""
        skip = allow_text and cls in TEXT_WIDGETS
        if not skip:
            try:
                widget.configure(takefocus=0)
            except tk.TclError:
                pass
        for child in widget.winfo_children():
            self.make_buttons_mouse_only(child, allow_text=allow_text)

    def _uses_pp_font(self):
        return normalize_text_style(self.settings.get("text_style")) == TEXT_STYLE_PP

    def _list_font(self):
        return YPP_LIST_FONT if self._uses_pp_font() else NOTEPAD_LIST_FONT

    def format_options(self):
        return {
            "show_brackets": bool(self.show_brackets.get()),
            "show_cc": bool(self.show_cc.get()),
            "show_avg": bool(self.show_avg.get()),
            "column_order": normalize_column_order(self.settings.get("column_order")),
            "text_spacing": normalize_text_spacing(self.settings.get("text_spacing", TEXT_SPACING_PP)),
            "names_align": normalize_names_align(self.settings.get("names_align", NAMES_ALIGN_LEFT)),
            "timer_mode": normalize_timer_mode(self.settings.get("timer_mode", "ci")),
            "ww_report_seconds": getattr(self, "ww_report_seconds", None),
            "ww_baron_haul_seconds": self._baron_haul_seconds_for_report(),
            "dashed_names": self.dashed_names,
            "name_conversions": self.settings.get("name_conversions") or [],
            "dnav_scores": normalize_dnav_scores(self.settings.get("dnav_scores")),
        }

    def apply_theme(self, window=None):
        colors = self.theme()
        style = ttk.Style()
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        style.configure(".", focusthickness=0, focuscolor=colors["bg"])
        style.configure("TButton", focusthickness=0, focuscolor=colors["entry_bg"])
        style.configure("TNotebook", focusthickness=0, focuscolor=colors["bg"])
        style.configure("TNotebook.Tab", focusthickness=0, focuscolor=colors["tab_bg"])
        style.configure("TFrame", background=colors["bg"])
        style.configure("TLabel", background=colors["bg"], foreground=colors["fg"])
        style.configure("TButton", background=colors["entry_bg"], foreground=colors["fg"])
        button_fg = list(style.map("TButton", "foreground"))
        button_bg = list(style.map("TButton", "background"))

        def without_disabled(items):
            kept = []
            for spec, value in items:
                states = spec if isinstance(spec, (tuple, list)) else (spec,)
                if "disabled" in states:
                    continue
                kept.append((spec, value))
            return kept

        style.map(
            "TButton",
            foreground=without_disabled(button_fg) + [("disabled", "#8A8A8A")],
            background=without_disabled(button_bg) + [("disabled", "#3A3A3A")],
        )
        style.configure(
            "Stack.TButton",
            background=colors["entry_bg"],
            foreground=colors["fg"],
            focusthickness=0,
            focuscolor=colors["entry_bg"],
            width=0,
        )
        style.map(
            "Stack.TButton",
            foreground=without_disabled(button_fg) + [("disabled", "#8A8A8A")],
            background=without_disabled(button_bg) + [("disabled", "#3A3A3A")],
        )
        style.configure(
            "Split.TButton",
            background=colors["entry_bg"],
            foreground=colors["fg"],
            padding=(1, 0),
            focusthickness=0,
            focuscolor=colors["entry_bg"],
            width=0,
        )
        style.map(
            "Split.TButton",
            foreground=without_disabled(button_fg) + [("disabled", "#8A8A8A")],
            background=without_disabled(button_bg) + [("disabled", "#3A3A3A")],
        )
        style.configure(
            "Remove.TButton",
            background=colors["entry_bg"],
            foreground=colors["fg"],
            padding=5,
            width=8,
            focusthickness=0,
            focuscolor=colors["entry_bg"],
        )
        style.map(
            "Remove.TButton",
            foreground=without_disabled(button_fg) + [("disabled", "#8A8A8A")],
            background=without_disabled(button_bg) + [("disabled", "#3A3A3A")],
        )
        style.configure("TLabelframe", background=colors["bg"], foreground=colors["fg"])
        style.configure("TLabelframe.Label", background=colors["bg"], foreground=colors["fg"])
        style.configure("TEntry", fieldbackground=colors["entry_bg"], foreground=colors["entry_fg"])
        style.configure("TCheckbutton", background=colors["bg"], foreground=colors["fg"])
        style.configure(
            "TScale",
            background=colors["bg"],
            troughcolor=colors["entry_bg"],
            bordercolor=colors["border"],
            lightcolor=colors["border"],
            darkcolor=colors["border"],
        )
        style.map("TScale", background=[("active", colors["bg"])])
        style.configure("TNotebook", background=colors["bg"], borderwidth=0)
        style.configure(
            "TNotebook.Tab",
            background=colors["tab_bg"],
            foreground=colors["tab_fg"],
            padding=(12, 6),
            borderwidth=1,
            focusthickness=0,
            focuscolor=colors["tab_bg"],
        )
        style.map(
            "TNotebook.Tab",
            background=[("selected", colors["tab_active_bg"]), ("active", colors["tab_hover_bg"])],
            foreground=[("selected", colors["tab_fg"]), ("active", colors["tab_fg"])],
            padding=[("selected", (12, 6)), ("active", (12, 6))],
            expand=[("selected", [0, 0, 0, 0])],
        )
        target = window or self.root
        target.configure(bg=colors["bg"])
        if window is None:
            self.top_frame.configure(bg=colors["bg"])
            self.left_controls.configure(bg=colors["bg"])
            self.mode_row.configure(bg=colors["bg"])
            self.settings_slot.configure(bg=colors["bg"])
            self.undo_slot.configure(bg=colors["bg"])
            self._paint_copy_slot()
            self.end_row.configure(bg=colors["bg"])
            self.undo_row.configure(bg=colors["bg"])
            self.copy_row.configure(bg=colors["bg"])
            self.options_row.configure(bg=colors["bg"])
            self.checks_frame.configure(bg=colors["bg"])
            self.quick_frame.configure(bg=colors["bg"])
            self.count_frame.configure(bg=colors["bg"])
            self.tab_strip.configure(bg=colors["tab_strip"])
            if hasattr(self, "output"):
                insert_width = 0 if self._uses_pp_font() else 2
                self.output.configure(
                    bg=colors["text_bg"],
                    fg=colors["text_fg"],
                    insertwidth=insert_width,
                    font=self._list_font(),
                )
                self._sync_native_selection_colors()
            if hasattr(self, "na_text") and self.na_text is not None:
                self.na_text.configure(bg=colors["text_bg"], fg=colors["text_fg"], font=self._list_font())
            self.mode_toggle.set_theme(colors)
            self.warning_icon.set_theme(colors)
            self.sel_label.configure(bg=colors["bg"], fg=colors["fg"])
            self.split_label.configure(bg=colors["bg"], fg=colors["fg"])
            self.spacing_label.configure(bg=colors["bg"], fg=colors["fg"])
            self.spacing_quick.set_theme(colors)
            self.split_quick.set_theme(colors)
            self.na_tab_btn.set_theme(colors)
            for box in (self.brackets_check, self.cc_check, self.avg_check):
                box.configure(bg=colors["bg"], fg=colors["fg"], activebackground=colors["bg"], activeforeground=colors["fg"], selectcolor=colors["entry_bg"], highlightthickness=0)
            self.update_tab_styles()
            self.update_waiting_box()
            self._lock_stack_buttons()

    def _lock_stack_buttons(self):
        self.root.update_idletasks()
        for slot, button, width in (
            (self.settings_slot, self.settings_btn, 95),
            (self.undo_slot, self.undo_btn, 80),
            (self.copy_slot, self.copy_btn, COPY_BUTTON_WIDTH),
        ):
            slot.configure(width=width, height=button.winfo_reqheight())
            slot.pack_propagate(False)
        self._place_copy_parts()

    def forage_offset_seconds(self):
        return TIMER_LAIR_OFFSET if self.settings.get("timer_mode") == "lair" else TIMER_CI_OFFSET

    def store_window_size(self):
        if self._timer_only_layout:
            return
        self.settings["window_width"] = max(WINDOW_MIN_W, int(self.root.winfo_width()))
        self.settings["window_height"] = max(WINDOW_MIN_H, int(self.root.winfo_height()))

    def is_blocked_duplicate(self, data):
        now = time.time()
        return self.last_accepted_data is not None and same_report(data, self.last_accepted_data) and now - self.last_accepted_at < DUPLICATE_BLOCK_SECONDS

    def mark_accepted(self, data):
        self.last_accepted_data = data
        self.last_accepted_at = time.time()

    def clear_duplicate_lock(self):
        self.last_accepted_data = None
        self.last_accepted_at = 0
        self.last_seen = None

    def maybe_show_startup_popup(self):
        if self.settings.get("show_startup_popup", True):
            self.show_startup_popup()

    def show_startup_popup(self):
        win = tk.Toplevel(self.root)
        win.title("Welcome")
        win.transient(self.root)
        win.grab_set()
        win.resizable(False, False)
        self.apply_theme(win)
        colors = self.theme()
        pad = 16
        dont_show = tk.BooleanVar(value=True)
        tk.Checkbutton(win, text="do not show this message again", variable=dont_show, onvalue=True, offvalue=False, bg=colors["bg"], fg=colors["fg"], activebackground=colors["bg"], activeforeground=colors["fg"], selectcolor=colors["entry_bg"], highlightthickness=0, font=("Segoe UI", 10)).pack(anchor="w", padx=pad, pady=(pad, 8))
        tk.Label(win, text=STARTUP_POPUP_TEXT, justify="left", wraplength=360, bg=colors["bg"], fg=colors["fg"], font=("Segoe UI", 10)).pack(anchor="w", padx=pad, pady=(0, 16))

        def close_popup():
            self.settings["show_startup_popup"] = not bool(dont_show.get())
            save_settings(self.settings)
            win.destroy()

        ttk.Button(win, text="OK", command=close_popup, width=10).pack(pady=(0, pad))
        win.protocol("WM_DELETE_WINDOW", close_popup)
        self.make_buttons_mouse_only(win, allow_text=False)
        win.update_idletasks()
        x = self.root.winfo_rootx() + max((self.root.winfo_width() - win.winfo_width()) // 2, 0)
        y = self.root.winfo_rooty() + max((self.root.winfo_height() - win.winfo_height()) // 2, 0)
        win.geometry(f"+{x}+{y}")

    def checkbox_order(self):
        order = []
        for key in normalize_column_order(self.settings.get("column_order")):
            if key in CHECKBOX_COLUMN_KEYS and key not in order:
                order.append(key)
        for key in CHECKBOX_COLUMN_KEYS:
            if key not in order:
                order.append(key)
        return order

    def rebuild_format_checks(self):
        for widget in (self.brackets_check, self.avg_check, self.cc_check):
            widget.pack_forget()
        mapping = {"brackets": self.brackets_check, "avg": self.avg_check, "cc": self.cc_check}
        for key in self.checkbox_order():
            mapping[key].pack(side="left", padx=(0, GAP_CHECK_BETWEEN))
        self.make_buttons_mouse_only(self.checks_frame)

    def timer_visibility(self):
        return normalize_timer_visibility(self.settings.get("timer_visibility", TIMER_VIS_SHOW))

    def pointer_inside_window(self):
        try:
            px, py = self.root.winfo_pointerxy()
            rx, ry = self.root.winfo_rootx(), self.root.winfo_rooty()
            rw, rh = self.root.winfo_width(), self.root.winfo_height()
            return rx <= px < rx + rw and ry <= py < ry + rh
        except tk.TclError:
            return False

    def on_window_enter(self, _event=None):
        self.pointer_over_window = True
        self.apply_timer_visibility()

    def on_window_leave(self, _event=None):
        self._schedule_pointer_refresh()

    def _schedule_pointer_refresh(self, _event=None):
        self.root.after(20, self._refresh_pointer_timer)

    def _refresh_pointer_timer(self):
        self.pointer_over_window = self.pointer_inside_window()
        self.apply_timer_visibility()

    def _counter_widgets(self):
        return (
            self.top_frame,
            self.end_row,
            self.undo_row,
            self.copy_row,
            self.options_row,
            self.tab_strip,
            self.out_frame,
        )

    def _remember_counter_window_size(self):
        width = self.root.winfo_width()
        height = self.root.winfo_height()
        if width < WINDOW_MIN_W or height < WINDOW_MIN_H:
            if self.settings.get("remember_window_size", False):
                width = int(self.settings.get("window_width", WINDOW_DEFAULT_W))
                height = int(self.settings.get("window_height", WINDOW_DEFAULT_H))
            else:
                width, height = WINDOW_DEFAULT_W, WINDOW_DEFAULT_H
        self._counter_window_size = (int(width), int(height))

    def _enter_timer_only_layout(self):
        self._remember_counter_window_size()
        self.hide_tab_menu()
        self.hide_identical_tip()
        for widget in self._counter_widgets():
            widget.pack_forget()
        self._timer_only_layout = True
        frame_w = TIMER_W + TIMER_ONLY_PAD * 2
        frame_h = TIMER_H + TIMER_ONLY_PAD_TOP + TIMER_ONLY_PAD
        self.root.configure(bg=self.theme()["bg"])
        self.root.minsize(frame_w, frame_h)
        self.root.resizable(False, False)
        self.root.geometry(f"{frame_w}x{frame_h}")

    def _leave_timer_only_layout(self):
        width, height = self._counter_window_size or (WINDOW_DEFAULT_W, WINDOW_DEFAULT_H)
        self._timer_only_layout = False
        self.root.resizable(True, True)
        self.root.minsize(WINDOW_MIN_W, WINDOW_MIN_H)
        self.root.geometry(f"{int(width)}x{int(height)}")
        self.top_frame.pack(fill="x", padx=GAP_WINDOW_X, pady=(GAP_WINDOW_TOP, 0))
        self.end_row.pack(fill="x", padx=GAP_WINDOW_X, pady=(0, GAP_BUTTON_STACK))
        self.undo_row.pack(fill="x", padx=GAP_WINDOW_X, pady=(0, GAP_BUTTON_STACK))
        self.copy_row.pack(fill="x", padx=GAP_WINDOW_X, pady=(0, GAP_BUTTON_STACK))
        self.options_row.pack(fill="x", padx=(GAP_WINDOW_X - 3, GAP_WINDOW_X), pady=(0, 0))
        self.tab_strip.pack(fill="x", padx=GAP_WINDOW_X, pady=(GAP_TAB_STRIP_TOP, 0))
        self.out_frame.pack(fill="both", expand=True, padx=GAP_WINDOW_X, pady=(GAP_OUTPUT_TOP, GAP_OUTPUT_BOTTOM))
        self.root.update_idletasks()

    def _sync_timer_gear(self):
        if getattr(self, "gear_window_id", None) is None:
            return
        show = bool(self.settings.get("timer_only_mode")) and self.pointer_inside_window()
        if show:
            self.timer_canvas.itemconfigure(self.gear_window_id, state="normal")
            self.timer_canvas.tag_raise(self.gear_window_id)
        else:
            self.timer_canvas.itemconfigure(self.gear_window_id, state="hidden")

    def apply_timer_only_mode(self):
        enabled = bool(self.settings.get("timer_only_mode"))
        if enabled and not self._timer_only_layout:
            self._enter_timer_only_layout()
        elif not enabled and self._timer_only_layout:
            self._leave_timer_only_layout()
        if enabled:
            self.stop_watch()
        else:
            self.start_watch()
        self.apply_timer_visibility()
        self._sync_timer_gear()
        self._refresh_running_ww_forage()
        self.update_timer_text()

    def apply_timer_visibility(self):
        if self.settings.get("timer_only_mode"):
            self.timer_canvas.place(
                relx=0,
                rely=0,
                x=TIMER_ONLY_PAD,
                y=TIMER_ONLY_PAD_TOP,
                anchor="nw",
                width=TIMER_W,
                height=TIMER_H,
            )
            try:
                self.root.tk.call("raise", self.timer_canvas._w)
            except tk.TclError:
                pass
            self._sync_timer_gear()
            return
        mode = self.timer_visibility()
        show = bool(self._plank_until) or mode == TIMER_VIS_SHOW or (mode == TIMER_VIS_HOVER and (self.pointer_over_window or self.pointer_inside_window()))
        if show:
            self.timer_canvas.place(relx=1.0, rely=0, x=TIMER_X, y=TIMER_Y, anchor="ne", width=TIMER_W, height=TIMER_H)
            try:
                self.root.tk.call("raise", self.timer_canvas._w)
            except tk.TclError:
                pass
        else:
            self.timer_canvas.place_forget()
        self._sync_timer_gear()

    def build_ui(self):
        self.top_frame = tk.Frame(self.root)
        self.top_frame.pack(fill="x", padx=GAP_WINDOW_X, pady=(GAP_WINDOW_TOP, 0))
        self.left_controls = tk.Frame(self.top_frame)
        self.left_controls.pack(side="left", anchor="n")
        self.mode_row = tk.Frame(self.left_controls)
        self.mode_row.pack(anchor="w", pady=(4, GAP_BUTTON_STACK))
        self.settings_slot = tk.Frame(self.mode_row, bg=self.theme()["bg"])
        self.settings_slot.pack(side="left", anchor="n")
        self.settings_btn = ttk.Button(self.settings_slot, text="Settings", command=self.open_settings, style="Stack.TButton")
        self.settings_btn.pack(fill="both", expand=True)
        self.end_row = tk.Frame(self.root)
        self.end_row.pack(fill="x", padx=GAP_WINDOW_X, pady=(0, GAP_BUTTON_STACK))
        self.session_action_btn = ttk.Button(self.end_row, text="end run", command=self.on_session_action, style="Stack.TButton")
        self.session_action_btn.pack(side="left")
        self.undo_row = tk.Frame(self.root)
        self.undo_row.pack(fill="x", padx=GAP_WINDOW_X, pady=(0, GAP_BUTTON_STACK))
        self.undo_slot = tk.Frame(self.undo_row, bg=self.theme()["bg"])
        self.undo_slot.pack(side="left")
        self.undo_btn = ttk.Button(self.undo_slot, text="undo delete", command=self.undo_delete, style="Stack.TButton")
        self.undo_btn.pack(fill="both", expand=True)
        self.copy_row = tk.Frame(self.root)
        self.copy_row.pack(fill="x", padx=GAP_WINDOW_X, pady=(0, GAP_BUTTON_STACK))
        self.copy_slot = tk.Frame(self.copy_row, bg=self.theme()["bg"])
        self.copy_slot.pack(side="left", padx=(0, GAP_BUTTON_BETWEEN))
        self._copy_pieces = None
        self._paste_pieces = None
        self._copy_part_buttons = []
        self._copy_part_frames = []
        self._copy_part_signature = ("single",)
        self.copy_btn = ttk.Button(self.copy_slot, text="Copy output", command=self.copy_output, style="Stack.TButton")
        self.copy_btn.pack(fill="both", expand=True)
        self.checks_frame = tk.Frame(self.copy_row)
        self.checks_frame.pack(side="left")
        check_opts = {"onvalue": True, "offvalue": False, "command": self.on_format_option_change}
        self.brackets_check = tk.Checkbutton(self.checks_frame, text="[1,2,3]", variable=self.show_brackets, **check_opts)
        self.avg_check = tk.Checkbutton(self.checks_frame, text=self.avg_check_label(), variable=self.show_avg, **check_opts)
        self.cc_check = tk.Checkbutton(self.checks_frame, text="(CC)", variable=self.show_cc, **check_opts)
        self.options_row = tk.Frame(self.root)
        self.options_row.pack(fill="x", padx=(GAP_WINDOW_X - 3, GAP_WINDOW_X), pady=(0, 0))
        self.quick_frame = tk.Frame(self.options_row)
        self.quick_frame.pack(side="left")
        self.spacing_quick = CompactTextSpacingToggle(self.quick_frame, command=self.on_quick_spacing, mode=self.settings.get("text_spacing", DEFAULT_SETTINGS["text_spacing"]), theme=self.theme())
        self.spacing_quick.set_text_style(self.settings.get("text_style", TEXT_STYLE_NOTEPAD))
        self.split_quick = CompactSplitToggle(
            self.quick_frame,
            command=self.on_quick_split,
            value=self.settings.get("split_long_text", DEFAULT_SETTINGS["split_long_text"]),
            theme=self.theme(),
        )
        label_opts = {"font": ("Segoe UI", 9), "anchor": "w", "bd": 0, "padx": 0, "pady": 0, "highlightthickness": 0}
        self.split_label = tk.Label(self.quick_frame, text="Split long text:", **label_opts)
        self.spacing_label = tk.Label(self.quick_frame, text="Spacing:", **label_opts)
        self.split_label.pack(side="left", padx=(3, 2))
        self.split_quick.pack(side="left", padx=(0, 11))
        self.spacing_label.pack(side="left", padx=(0, 2))
        self.spacing_quick.pack(side="left", padx=(0, 4))
        self.count_frame = tk.Frame(self.quick_frame, bg=self.theme()["bg"])
        self.count_frame.pack(side="left")
        self.warning_icon = WarningIcon(self.count_frame, theme=self.theme())
        self.sel_count = tk.StringVar(value="")
        self.sel_label = tk.Label(
            self.count_frame,
            textvariable=self.sel_count,
            font=("Segoe UI", 9),
            width=4,
            anchor="w",
            bg=self.theme()["bg"],
            fg=self.theme()["fg"],
        )
        self.warning_icon.pack(side="left", padx=(3, 0))
        self.sel_label.pack(side="left", padx=(2, 0))
        self.na_tab_btn = CompactAddNaButton(self.options_row, command=self.add_na_tab, theme=self.theme())
        self.na_tab_btn.pack(side="right")
        self.rebuild_format_checks()
        self.tab_strip = tk.Frame(self.root, height=TAB_STRIP_HEIGHT)
        self.tab_strip.pack(fill="x", padx=GAP_WINDOW_X, pady=(GAP_TAB_STRIP_TOP, 0))
        self.tab_strip.pack_propagate(False)
        self.out_frame = ttk.Frame(self.root, padding=GAP_OUTPUT_FRAME)
        self.out_frame.pack(fill="both", expand=True, padx=GAP_WINDOW_X, pady=(GAP_OUTPUT_TOP, GAP_OUTPUT_BOTTOM))
        self.na_text = None
        self.output = scrolledtext.ScrolledText(
            self.out_frame,
            font=self._list_font(),
            wrap="none",
            spacing1=0,
            spacing2=0,
            spacing3=0,
            insertwidth=0 if self._uses_pp_font() else 2,
        )
        self.output.tag_configure("ypp_src", elide=True)
        self._remember_selection_colors()
        self._sync_native_selection_colors()
        self._ypp_images = []
        self._ypp_lines = []
        self._ypp_spans = []
        self._output_plain = ""
        self._ypp_anchor = None
        self._ypp_head = None
        self._ypp_goal_x = None
        self._ypp_caret_on = True
        self._caret_job = None
        self._caret = tk.Frame(self.output, width=1, height=YPP_FONT_HEIGHT, bg=self.theme()["text_fg"], highlightthickness=0, bd=0)
        self._caret.bind("<Button-1>", self._ypp_caret_press)
        self._caret.bind("<B1-Motion>", self._ypp_caret_drag)
        self.output.pack(fill="both", expand=True)
        self.output.configure(yscrollcommand=self._ypp_yscroll, xscrollcommand=lambda *_a: self._ypp_place_caret())
        self.output.bind("<Button-1>", self._ypp_on_press)
        self.output.bind("<Shift-Button-1>", self._ypp_on_press)
        self.output.bind("<B1-Motion>", self._ypp_on_drag)
        self.output.bind("<Double-Button-1>", self._ypp_on_double)
        self.output.bind("<Triple-Button-1>", self._ypp_on_triple)
        self.output.bind("<Key>", self._ypp_on_key)
        self.output.bind("<<Paste>>", self._ypp_paste)
        self.output.bind("<Control-v>", self._ypp_paste)
        self.output.bind("<Control-V>", self._ypp_paste)
        self.output.bind("<Control-a>", self._ypp_select_all)
        self.output.bind("<Control-A>", self._ypp_select_all)
        self.output.bind("<Control-c>", self._ypp_copy_selection)
        self.output.bind("<Control-C>", self._ypp_copy_selection)
        self.output.bind("<Control-Insert>", self._ypp_copy_selection)
        self.output.bind("<MouseWheel>", lambda _e: self.output.after_idle(self._ypp_place_caret), add="+")
        self._caret_job = self.output.after(530, self._ypp_blink)
        self.output.bind("<<Selection>>", self.update_selection_count)
        self.output.bind("<ButtonRelease-1>", self.update_selection_count)
        self.root.bind("<Button-1>", self._on_outside_report_click, add="+")
        self.output.bind("<KeyRelease>", self.update_selection_count)
        self.timer_canvas = tk.Canvas(self.root, width=TIMER_W, height=TIMER_H, bg=TIMER_BG, highlightthickness=0, highlightbackground="#CCCCCC")
        self.timer_low_band_id = self.timer_canvas.create_rectangle(
            0, 0, 0, 0, fill=TIMER_LOW_RED, outline="", state="hidden"
        )
        self.timer_ph_id = self.timer_canvas.create_text(TIMER_CENTER_X, INSTA_SIZE_Y, anchor="center", fill="black", font=("Segoe UI", INSTA_SIZE_FONT_SIZE, "bold"), text="")
        self.timer_num_id = self.timer_canvas.create_text(TIMER_CENTER_X - TIMER_NUMBER_LEFT, TIMER_CENTER_Y, anchor="center", fill="black", font=("Consolas", TIMER_FONT_SIZE, "bold"), text=self._format_forage_number(0))
        self.ww_total_id = self.timer_canvas.create_text(
            TIMER_CENTER_X,
            WW_TOTAL_Y,
            anchor="center",
            fill="black",
            font=("Consolas", WW_TOTAL_FONT_SIZE, "bold"),
            text="",
            state="hidden",
        )
        self.plank_text_id = self.timer_canvas.create_text(
            TIMER_W / 2 + PLANK_TEXT_DX,
            TIMER_H / 2,
            anchor="center",
            justify="center",
            fill="black",
            font=("Segoe UI", 32, "bold"),
            text="",
            state="hidden",
        )
        self.plank_swab_id = self.timer_canvas.create_text(
            TIMER_W / 2 + PLANK_TEXT_DX,
            TIMER_H / 2,
            anchor="center",
            justify="center",
            fill="black",
            font=("Segoe UI", 32, "bold"),
            text="",
            state="hidden",
        )
        rumble_font = ("Consolas", TIMER_FONT_SIZE, "bold")
        self.rumble_left_id = self.timer_canvas.create_text(TIMER_CENTER_X - RUMBLE_COLON_PAD, TIMER_CENTER_Y, anchor="e", fill="black", font=rumble_font, text="", state="hidden")
        self.rumble_colon_id = self.timer_canvas.create_text(TIMER_CENTER_X, TIMER_CENTER_Y, anchor="center", fill="black", font=rumble_font, text="", state="hidden")
        self.rumble_right_id = self.timer_canvas.create_text(TIMER_CENTER_X + RUMBLE_COLON_PAD, TIMER_CENTER_Y, anchor="w", fill="black", font=rumble_font, text="", state="hidden")
        self.chart_percent_id = self.timer_canvas.create_text(
            TIMER_CENTER_X,
            TIMER_CENTER_Y,
            anchor="center",
            fill="black",
            font=("Segoe UI", CHART_PERCENT_FONT_SIZE, "bold"),
            text="",
            state="hidden",
        )
        self._nav_moon_img = dnav_moon_photo()
        self.chart_moon_left_id = self.timer_canvas.create_image(
            TIMER_CENTER_X, TIMER_CENTER_Y, image=self._nav_moon_img, anchor="e", state="hidden"
        )
        self.chart_moon_right_id = self.timer_canvas.create_image(
            TIMER_CENTER_X, TIMER_CENTER_Y, image=self._nav_moon_img, anchor="w", state="hidden"
        )
        self.mode_toggle = CompactModeToggle(
            self.timer_canvas,
            command=self.on_mode_change,
            mode=self.settings.get("timer_mode", "ci"),
            theme=self.theme(),
        )
        self.mode_window_id = self.timer_canvas.create_window(
            TIMER_BUTTON_LEFT, TIMER_BUTTON_TOP, window=self.mode_toggle, anchor="nw"
        )
        self._rumble_img = rumble_orange_photo()
        self._plank_img = plank_swabbie_recolor_photo()
        self._plank_border_img = plank_button_border_photo(self._plank_img)
        plank_left, plank_top = self._plank_button_origin()
        self.plank_border_id = self.timer_canvas.create_image(
            plank_left - PLANK_BUTTON_BORDER,
            plank_top - PLANK_BUTTON_BORDER,
            image=self._plank_border_img,
            anchor="nw",
            state="hidden",
        )
        self.plank_button_id = self.timer_canvas.create_image(
            plank_left,
            plank_top,
            image=self._plank_img,
            anchor="nw",
        )
        rumble_top = self._rumble_button_top()
        self.rumble_button_id = self.timer_canvas.create_image(
            TIMER_BUTTON_LEFT,
            rumble_top + self._rumble_img.height(),
            image=self._rumble_img,
            anchor="sw",
        )
        self._pause_img = timer_pause_overlay_photo("pause")
        self._play_img = timer_pause_overlay_photo("play")
        self.pause_overlay_id = self.timer_canvas.create_image(
            0, 0, image=self._pause_img, anchor="nw", state="hidden"
        )
        self.timer_canvas.tag_raise(self.mode_window_id)
        self.gear_button = GearButton(self.timer_canvas, command=self.open_settings)
        self.gear_window_id = self.timer_canvas.create_window(
            TIMER_BUTTON_LEFT + CompactModeToggle.WIDTH + GEAR_MARGIN,
            TIMER_BUTTON_TOP,
            window=self.gear_button,
            anchor="nw",
            state="hidden",
        )
        self.timer_canvas.bind("<Button-1>", self.on_timer_box_click)
        self.timer_canvas.bind("<Motion>", self.on_timer_box_motion)
        self.timer_canvas.bind("<Enter>", self.on_timer_box_enter)
        self.timer_canvas.bind("<Leave>", self.on_timer_box_leave)
        self.mode_toggle.bind("<Enter>", self.on_mode_toggle_enter, add="+")
        self.mode_toggle.bind("<Leave>", self._schedule_pointer_refresh, add="+")
        self.gear_button.bind("<Enter>", self.on_timer_box_enter, add="+")
        self.gear_button.bind("<Leave>", self._schedule_pointer_refresh, add="+")
        self.apply_timer_visibility()
        self.apply_timer_button_visibility()
        self.refresh_tabs()
        self.update_undo_button()
        self._ensure_na_column()
        self.root.update_idletasks()

    def _ensure_na_column(self):
        show_na = bool(self.settings.get("show_na_toggle", False))
        show = show_na or self.current_tab_key() in ("avg", "sheet")
        if show and self.na_text is None:
            self.na_text = tk.Text(
                self.out_frame,
                width=3,
                font=self._list_font(),
                wrap="none",
                bg=self.theme()["text_bg"],
                fg=self.theme()["text_fg"],
                highlightthickness=0,
                borderwidth=0,
                takefocus=0,
            )
            self.na_text.configure(
                spacing1=0,
                spacing2=0,
                spacing3=0,
                padx=0,
                pady=self._list_text_inset(),
            )
            def _block(event):
                return "break"
            self.na_text.bind("<Key>", _block)
            self.na_text.bind("<KeyPress>", _block)
            self.na_text.bind("<KeyRelease>", _block)
            self.na_text.bind("<<Paste>>", _block)
            self.na_text.bind("<<Cut>>", _block)
            self.na_text.bind("<<Clear>>", _block)
            self.na_text.pack(side="left", fill="y", before=self.output)
            self.output.pack_forget()
            self.output.pack(side="left", fill="both", expand=True)
            self._bind_scroll_sync()
        elif not show and self.na_text is not None:
            self.na_text.destroy()
            self.na_text = None
            self.output.pack_forget()
            self.output.pack(fill="both", expand=True)
            self._clear_na_buttons()

    def _list_text_inset(self):
        border = 0
        pad = 0
        try:
            border = int(self.output.cget("borderwidth"))
        except (tk.TclError, TypeError, ValueError):
            border = 0
        try:
            pad = int(str(self.output.cget("pady")).split()[0])
        except (tk.TclError, TypeError, ValueError):
            pad = 0
        return border + pad

    def _bind_scroll_sync(self):
        if self.na_text is None:
            return
        self.output.configure(yscrollcommand=self._ypp_yscroll)
        self.na_text.bind("<MouseWheel>", lambda e: self.output.event_generate("<MouseWheel>", delta=e.delta))

    def _clear_na_buttons(self):
        for btn in self.na_buttons:
            try:
                btn.destroy()
            except tk.TclError:
                pass
        self.na_buttons.clear()

    def _hide_rumble_clock(self):
        for item in (self.rumble_left_id, self.rumble_colon_id, self.rumble_right_id):
            self.timer_canvas.itemconfigure(item, state="hidden")

    def _show_rumble_clock(self, text, drop=RUMBLE_DROP):
        left, right = str(text).split(":", 1)
        minutes = left[1:] if left.startswith("-") else left
        size = RUMBLE_FONT_SIZE if minutes.isdigit() and int(minutes) >= 10 else TIMER_FONT_SIZE
        font = ("Consolas", size, "bold")
        self.timer_canvas.itemconfigure(self.timer_num_id, text="", state="hidden")
        self.timer_canvas.itemconfigure(self.rumble_left_id, text=left, font=font, state="normal")
        self.timer_canvas.itemconfigure(self.rumble_colon_id, text=":", font=font, state="normal")
        self.timer_canvas.itemconfigure(self.rumble_right_id, text=right, font=font, state="normal")
        self.timer_canvas.coords(self.rumble_colon_id, TIMER_CENTER_X, TIMER_CENTER_Y)
        self.timer_canvas.coords(self.rumble_left_id, TIMER_CENTER_X - RUMBLE_COLON_PAD, TIMER_CENTER_Y)
        self.timer_canvas.coords(self.rumble_right_id, TIMER_CENTER_X + RUMBLE_COLON_PAD, TIMER_CENTER_Y)
        boxes = [self.timer_canvas.bbox(item) for item in (self.rumble_left_id, self.rumble_colon_id, self.rumble_right_id)]
        if all(boxes):
            mid_x = (min(box[0] for box in boxes) + max(box[2] for box in boxes)) / 2
            mid_y = (min(box[1] for box in boxes) + max(box[3] for box in boxes)) / 2
            shift_x = TIMER_CENTER_X - mid_x
            shift_y = TIMER_CENTER_Y + drop - mid_y
            for item in (self.rumble_left_id, self.rumble_colon_id, self.rumble_right_id):
                x, y = self.timer_canvas.coords(item)
                self.timer_canvas.coords(item, x + shift_x, y + shift_y)

    def _center_insta_label(self):
        box = self.timer_canvas.bbox(self.timer_ph_id)
        if not box:
            return
        mid_x = (box[0] + box[2]) / 2
        x, y = self.timer_canvas.coords(self.timer_ph_id)
        self.timer_canvas.coords(self.timer_ph_id, x + (TIMER_CENTER_X - mid_x), y)

    def _maybe_plank_swabbie(self, force=False):
        due = plank_swabbie_due(self.entries, self.settings.get("timer_mode"))
        if not due and not force:
            self._plank_sound_marker = None
            return
        marker = (id(self.entries), len(self.entries))
        if marker != self._plank_sound_marker:
            self._plank_sound_marker = marker
            if self.settings.get("sound_plank_swabbie", True):
                play_sound(SOUND_PLANK, self.settings.get("sound_plank_volume", DEFAULT_SETTINGS["sound_plank_volume"]))
        if not force and not self.settings.get("plank_swabbie_reminder", True):
            return
        self._start_plank_alert(ignore_setting=force)

    def _plank_font_size(self):
        target_w = TIMER_W - 4
        target_h = TIMER_H - 2
        best = 12
        for size in range(12, 80):
            fitted = tkfont.Font(family="Segoe UI", size=size, weight="bold")
            too_wide = fitted.measure("swabbie") > target_w
            too_tall = fitted.metrics("linespace") * 2 > target_h
            if too_wide or too_tall:
                break
            best = size
        return best

    def _cancel_plank_jobs(self):
        for job in self._plank_jobs:
            try:
                self.root.after_cancel(job)
            except tk.TclError:
                pass
        self._plank_jobs = []

    def _queue_plank(self, delay, fn):
        self._plank_jobs.append(self.root.after(delay, fn))

    def _paint_timer_bg(self, color):
        if str(self.timer_canvas.cget("bg")) != color:
            self.timer_canvas.configure(bg=color)
        self.mode_toggle.set_backdrop(color)
        gear = getattr(self, "gear_button", None)
        if gear is not None:
            gear.set_backdrop(color)
        self._hide_timer_low_band()

    def _hide_timer_low_band(self):
        band = getattr(self, "timer_low_band_id", None)
        if band is None:
            return
        self.timer_canvas.itemconfigure(band, state="hidden")

    def _show_timer_low_band(self):
        if str(self.timer_canvas.itemcget(self.timer_num_id, "state")) == "hidden":
            self._hide_timer_low_band()
            return
        box = self.timer_canvas.bbox(self.timer_num_id)
        if not box:
            self._hide_timer_low_band()
            return
        font = tkfont.Font(font=self.timer_canvas.itemcget(self.timer_num_id, "font"))
        linespace = font.metrics("linespace")
        size = abs(int(float(font.cget("size"))))
        ink = max(1, int(round(size * TIMER_DIGIT_INK_RATIO)))
        trim = max(0, (linespace - ink) // 2)
        left = box[0] - TIMER_LOW_BAND_PAD_X
        top = box[1] + trim - TIMER_LOW_BAND_PAD_Y
        right = box[2] + TIMER_LOW_BAND_PAD_X
        bottom = box[3] - trim + TIMER_LOW_BAND_PAD_Y
        if str(self.timer_canvas.itemcget(self.ww_total_id, "state")) != "hidden":
            below = self.timer_canvas.bbox(self.ww_total_id)
            if below:
                bottom = min(bottom, below[1] - 3)
        left = max(2, left)
        right = min(TIMER_W - 2, right)
        bottom = min(TIMER_H - 2, bottom)
        if right - left < 8 or bottom - top < 8:
            self._hide_timer_low_band()
            return
        self.timer_canvas.coords(self.timer_low_band_id, left, top, right, bottom)
        self.timer_canvas.itemconfigure(self.timer_low_band_id, state="normal", fill=TIMER_LOW_RED, outline="")
        self.timer_canvas.tag_lower(self.timer_low_band_id)

    def _raise_plank_text(self):
        if not self._plank_until:
            return
        try:
            self.timer_canvas.tag_raise(self.plank_text_id)
            self.timer_canvas.tag_raise(self.plank_swab_id)
            self._raise_timer_side_buttons()
            if self.mode_window_id is not None:
                self.timer_canvas.tag_raise(self.mode_window_id)
            if getattr(self, "gear_window_id", None) is not None and self._timer_only_layout:
                self.timer_canvas.tag_raise(self.gear_window_id)
        except tk.TclError:
            pass

    def _show_plank_text(self):
        self._hide_rumble_clock()
        self.timer_canvas.itemconfigure(self.timer_ph_id, text="", state="hidden")
        self.timer_canvas.itemconfigure(self.timer_num_id, text="", state="hidden")
        self.timer_canvas.itemconfigure(self.ww_total_id, text="", state="hidden")
        self.timer_canvas.itemconfigure(self.chart_percent_id, text="", state="hidden")
        self.timer_canvas.itemconfigure(self.chart_moon_left_id, state="hidden")
        self.timer_canvas.itemconfigure(self.chart_moon_right_id, state="hidden")
        size = self._plank_font_size()
        font = ("Segoe UI", size, "bold")
        line = tkfont.Font(family="Segoe UI", size=size, weight="bold").metrics("linespace")
        cx = TIMER_W / 2 + PLANK_TEXT_DX
        cy = TIMER_H / 2
        self.timer_canvas.itemconfigure(self.plank_text_id, text="Plank", font=font, fill="black", state="normal")
        self.timer_canvas.itemconfigure(self.plank_swab_id, text="swabbie", font=font, fill="black", state="normal")
        self.timer_canvas.coords(self.plank_text_id, cx, cy - line / 2)
        self.timer_canvas.coords(self.plank_swab_id, cx, cy + line / 2 - PLANK_SWABBIE_LIFT)
        self._raise_plank_text()

    def _set_plank_color(self, orange, gen):
        if gen != self._plank_gen or not self._plank_until:
            return
        self._paint_timer_bg(PLANK_ORANGE if orange else TIMER_BG)

    def _start_plank_alert(self, ignore_setting=False):
        if not ignore_setting and not self.settings.get("plank_swabbie_reminder", True):
            return
        if self._plank_button_armed:
            self._plank_button_armed = False
            self._sync_plank_button_border()
        self._cancel_plank_jobs()
        self._plank_gen += 1
        gen = self._plank_gen
        self._plank_until = time.time() + (PLANK_HOLD_MS / 1000.0)
        self._show_plank_text()
        self._set_plank_color(True, gen)
        self.apply_timer_visibility()
        half = PLANK_FLASH_SPAN_MS // (PLANK_FLASHES * 2 - 1)
        for i in range(PLANK_FLASHES):
            self._queue_plank(i * 2 * half, lambda gen=gen: self._set_plank_color(True, gen))
            if i + 1 < PLANK_FLASHES:
                self._queue_plank((i * 2 + 1) * half, lambda gen=gen: self._set_plank_color(False, gen))
        self._queue_plank(PLANK_HOLD_MS, lambda gen=gen: self._end_plank_alert(gen))

    def _dismiss_plank_alert(self):
        if not self._plank_until:
            return False
        self._cancel_plank_jobs()
        self._plank_gen += 1
        self._plank_until = 0
        try:
            self.timer_canvas.itemconfigure(self.plank_text_id, text="", state="hidden")
            self.timer_canvas.itemconfigure(self.plank_swab_id, text="", state="hidden")
            self._paint_timer_bg(TIMER_BG)
        except tk.TclError:
            pass
        return True

    def _end_plank_alert(self, gen):
        if gen != self._plank_gen:
            return
        self._dismiss_plank_alert()
        try:
            self.update_timer_text()
            self.apply_timer_visibility()
        except tk.TclError:
            pass

    def set_timer_display(self, number, label="", rumble=False):
        # Plank covers the clock. The timer underneath keeps its own time.
        if self._plank_until:
            return
        self.timer_canvas.itemconfigure(
            self.timer_ph_id,
            text=label,
            state="normal" if label else "hidden",
        )
        self.timer_canvas.coords(self.timer_ph_id, TIMER_CENTER_X, INSTA_SIZE_Y)
        if label:
            self._center_insta_label()
        if ":" in str(number):
            drop = RUMBLE_DROP if rumble else 0
            self._show_rumble_clock(number, drop)
            self._show_chart_percent(TIMER_CENTER_Y + drop)
            self._sync_ww_total_label(not rumble)
            return
        self._hide_rumble_clock()
        self.timer_canvas.itemconfigure(
            self.timer_num_id,
            text=number,
            font=("Consolas", TIMER_FONT_SIZE, "bold"),
            state="normal",
        )
        self.timer_canvas.coords(self.timer_num_id, TIMER_CENTER_X - TIMER_NUMBER_LEFT, TIMER_CENTER_Y)
        self._show_chart_percent(TIMER_CENTER_Y)
        self._sync_ww_total_label(True)

    def _shown_seconds_left(self):
        # Seconds still left on a countdown. Rumble clocks are not included.
        if not self.timer_running or self.timer_started_at is None:
            return None
        kind = self.timer_kind
        elapsed_exact = self._timer_elapsed_seconds()
        elapsed = int(elapsed_exact)
        if kind == "forage":
            offset = self.forage_offset_seconds()
            if self.settings.get("forage_count") == "down":
                return TIMER_MAX_SECONDS + offset - elapsed
            return TIMER_MAX_SECONDS - (elapsed - offset)
        if kind == "gather":
            return self.gather_start - elapsed
        if kind == "ww_forage":
            value = self.ww_forage_start - elapsed_exact
            if value > 0:
                return math.floor(value)
            return value
        return None

    def _timer_face(self, green):
        limit = normalize_timer_low_seconds(self.settings.get("timer_low_seconds", 0))
        left = self._shown_seconds_left()
        low = limit > 0 and left is not None and 0 < left <= limit
        if low and green:
            return DNAV_GREEN, True
        if low:
            return TIMER_LOW_RED, False
        if green:
            return DNAV_GREEN, False
        return TIMER_BG, False

    def _set_timer_backdrop(self, green):
        color, show_band = self._timer_face(bool(green))
        self._paint_timer_bg(color)
        if show_band:
            self._show_timer_low_band()

    def _hide_chart_percent(self):
        self.timer_canvas.itemconfigure(self.chart_percent_id, text="", state="hidden")
        self.timer_canvas.itemconfigure(self.chart_moon_left_id, state="hidden")
        self.timer_canvas.itemconfigure(self.chart_moon_right_id, state="hidden")
        if getattr(self, "mode_toggle", None) is not None:
            self._set_timer_backdrop(False)

    def _show_chart_percent(self, y):
        mode = normalize_dnav_display(self.settings.get("show_dnav_100", DNAV_DISPLAY_SHOW))
        if not self.chart_percent or mode == DNAV_DISPLAY_HIDE:
            self._hide_chart_percent()
            return
        y -= CHART_PERCENT_LIFT
        self.timer_canvas.itemconfigure(
            self.chart_percent_id,
            text=self.chart_percent,
            font=("Segoe UI", CHART_PERCENT_FONT_SIZE, "bold"),
            state="normal",
        )
        self.timer_canvas.coords(self.chart_percent_id, TIMER_CENTER_X - CHART_PERCENT_LEFT, y)
        box = self.timer_canvas.bbox(self.chart_percent_id)
        gap = 2
        if box:
            left, right = box[0], box[2]
        else:
            left = right = TIMER_CENTER_X
        self.timer_canvas.coords(self.chart_moon_left_id, left - gap - CHART_MOON_SPREAD, y)
        self.timer_canvas.coords(self.chart_moon_right_id, right + gap + CHART_MOON_SPREAD, y)
        left_state = "hidden" if self._timer_only_layout else "normal"
        self.timer_canvas.itemconfigure(self.chart_moon_left_id, state=left_state)
        self.timer_canvas.itemconfigure(self.chart_moon_right_id, state="normal")
        if left_state == "normal":
            self.timer_canvas.tag_raise(self.chart_moon_left_id)
        self.timer_canvas.tag_raise(self.chart_percent_id)
        self.timer_canvas.tag_raise(self.chart_moon_right_id)
        green = mode == DNAV_DISPLAY_GREEN and self.chart_percent == "100%"
        self._set_timer_backdrop(green)

    def set_chart_percent(self, text):
        complete = text == "100%" and self.chart_percent != "100%"
        self.chart_percent = text
        self.update_timer_text()
        if complete and self.settings.get("sound_dnav_complete", True):
            play_sound(SOUND_DNAV, self.settings.get("sound_dnav_volume", DEFAULT_SETTINGS["sound_dnav_volume"]))

    def avg_check_label(self):
        mode = normalize_timer_mode(self.settings.get("timer_mode", "ci"))
        return "PPM" if mode == "ww" else "Avg"

    def sync_avg_check_label(self):
        self.avg_check.configure(text=self.avg_check_label())

    def _ww_total_text(self):
        if normalize_timer_mode(self.settings.get("timer_mode")) != "ww":
            return ""
        if not self._chat_log_selected():
            return ""
        standing = self.ww_standing
        total = self.ww_standing_total
        if standing is None or not total:
            return ""
        return format_ww_total_clock(self._ww_display_allotted_seconds())

    def _sync_ww_total_label(self, show=True):
        text = ""
        if show and not self._plank_until:
            text = self._ww_total_text()
        self.timer_canvas.itemconfigure(
            self.ww_total_id,
            text=text,
            state="normal" if text else "hidden",
        )

    def on_mode_change(self, mode):
        self.settings["timer_mode"] = mode
        save_settings(self.settings)
        self.sync_avg_check_label()
        self._sync_ww_total_label(True)
        self.apply_timer_button_visibility()
        self.render_current_tab()

    def apply_detected_mode(self, mode):
        if mode not in TIMER_MODES or self.settings.get("timer_mode") == mode:
            return
        self.settings["timer_mode"] = mode
        save_settings(self.settings)
        self.mode_toggle.set_mode(mode)
        self.sync_avg_check_label()
        self._sync_ww_total_label(True)
        self.apply_timer_button_visibility()
        self.render_current_tab()

    def on_format_option_change(self):
        self.settings["show_brackets"] = bool(self.show_brackets.get())
        self.settings["show_cc"] = bool(self.show_cc.get())
        self.settings["show_avg"] = bool(self.show_avg.get())
        save_settings(self.settings)
        self.render_current_tab()

    def on_quick_spacing(self, mode):
        self.settings["text_spacing"] = normalize_text_spacing(mode)
        save_settings(self.settings)
        self.render_current_tab()

    def on_quick_split(self, value):
        self.settings["split_long_text"] = bool(value)
        save_settings(self.settings)
        self.render_current_tab()

    def _new_na_tab_entry(self, roster, has_prior):
        self._na_tab_serial = getattr(self, "_na_tab_serial", 0) + 1
        entry = build_na_tab_entry(roster, self._na_tab_serial)
        ww_mode = normalize_timer_mode(self.settings.get("timer_mode")) == "ww"
        time_known = self.ww_standing is not None and self.ww_standing_total is not None
        if ww_mode and not time_known:
            if has_prior:
                entry["_ww_time_unknown"] = True
            else:
                entry["_ww_seconds"] = float(TIMER_MAX_SECONDS)
        else:
            allotted = ww_allotted_seconds(self.ww_standing, self.ww_standing_total)
            entry["_ww_full_seconds"] = allotted
            entry["_ww_seconds"] = allotted
        return entry

    def add_na_tab(self):
        if self.session_state == "waiting":
            self.start_new_session()
        if self.session_state != "running":
            return
        self.last_accepted_data = None
        self.last_accepted_at = 0
        entry = self._new_na_tab_entry(self.entries, bool(self.entries))
        if self.timer_running and self.timer_kind == "ww_forage":
            entry["_ww_forage_gen"] = getattr(self, "_ww_forage_gen", None)
        self.entries.append(entry)
        self.selected_tab = str(len(self.entries))
        self.preview_tab = None
        self._maybe_plank_swabbie(force=self._plank_button_forces_alert())
        if self.timer_running and self.timer_kind == "ww_forage":
            self._set_ww_forage_clock()
            self.update_timer_text()
        self.refresh_tabs()
        self.render_current_tab()

    def add_na_tab_before(self, key):
        self.hide_tab_menu()
        if self.session_state != "running":
            return
        try:
            index = int(key) - 1
        except ValueError:
            return
        if not (0 <= index < len(self.entries)):
            return
        self.last_accepted_data = None
        self.last_accepted_at = 0
        entry = self._new_na_tab_entry(self.entries[: index + 1], index > 0)
        entry.pop("_ww_seconds", None)
        entry.pop("_ww_full_seconds", None)
        entry.pop("_ww_flat_tab1", None)
        entry.pop("_ww_was_unknown", None)
        entry.pop("_ww_time_unknown", None)
        entry.pop("_ww_forage_gen", None)
        entry["_ww_time_na"] = True
        previous_first = self.entries[0]
        self.entries.insert(index, entry)
        if self.entries[0] is not previous_first:
            restore_ww_full_seconds(previous_first)
        self.selected_tab = str(index + 1)
        self.preview_tab = None
        self._maybe_plank_swabbie(force=self._plank_button_forces_alert())
        if self.timer_running and self.timer_kind == "ww_forage":
            self._set_ww_forage_clock()
            self.update_timer_text()
        self.refresh_tabs()
        self.render_current_tab()

    def update_session_action_button(self):
        if self.session_state == "running":
            self.session_action_btn.configure(text="end run")
        elif self.session_state == "waiting":
            self.session_action_btn.configure(text="waiting for DR")
        else:
            self.session_action_btn.configure(text="new run")

    def update_undo_button(self):
        self.undo_btn.configure(state="normal" if self.deleted_stack else "disabled")

    def start_new_session(self):
        self.session_state = "running"
        self.entries = []
        self.deleted_stack = []
        self.last_data = None
        self.selected_tab = "latest"
        self.preview_tab = None
        self.hide_tab_menu()
        self.clear_duplicate_lock()
        self.update_session_action_button()
        self.update_undo_button()
        self.refresh_tabs()
        self.render_current_tab()

    def remember_finished_run(self, entries=None):
        if entries is None:
            source = self.entries_for_tab("sheet")
        else:
            pairs = self.settings.get("name_conversions") or []
            if self.settings.get("convert_on_sheet_tab"):
                source = converted_entries(entries, pairs)
            else:
                source = entries
        text = format_sheet_entries(
            source,
            self.settings.get("ocean", "Emerald"),
            SHEET_FORMAT_BOTH,
            dashed_names=self.dashed_names,
            name_conversions=self.settings.get("name_conversions"),
            include_ww_times=True,
            label_single_forage=True,
            dnav_scores=self.settings.get("dnav_scores"),
        )
        text = (text or "").strip("\n")
        if not text.strip():
            return
        runs = [text] + list(self.settings.get("past_runs") or [])
        self.settings["past_runs"] = normalize_past_runs(runs)
        save_settings(self.settings)
        if self.settings.get("save_run_history"):
            try:
                append_run_history(text, self.settings.get("history_file_type"))
            except (OSError, zipfile.BadZipFile):
                pass

    def stop_session(self):
        if self.session_state != "running":
            return
        self.remember_finished_run()
        self.clear_duplicate_lock()
        self.preview_tab = None
        self.hide_tab_menu()
        self.session_state = "waiting" if self.settings.get("auto_new_run", False) else "stopped"
        self.update_session_action_button()
        self.refresh_tabs()
        self.render_current_tab()

    def confirm_end_run(self):
        win = tk.Toplevel(self.root)
        win.title("End run")
        win.transient(self.root)
        win.grab_set()
        win.resizable(False, False)
        self.apply_theme(win)
        ttk.Label(win, text="end run?", font=("Segoe UI", 12)).pack(padx=24, pady=(18, 12))
        buttons = ttk.Frame(win)
        buttons.pack(pady=(0, 16))
        result = {"ok": False}

        def yes():
            result["ok"] = True
            win.destroy()

        def no():
            win.destroy()

        ttk.Button(buttons, text="Yes", command=yes, width=8).pack(side="left", padx=6)
        ttk.Button(buttons, text="No", command=no, width=8).pack(side="left", padx=6)
        win.protocol("WM_DELETE_WINDOW", no)
        self.make_buttons_mouse_only(win, allow_text=False)
        win.update_idletasks()
        x = self.root.winfo_rootx() + max((self.root.winfo_width() - win.winfo_width()) // 2, 0)
        y = self.root.winfo_rooty() + max((self.root.winfo_height() - win.winfo_height()) // 2, 0)
        win.geometry(f"+{x}+{y}")
        self.root.wait_window(win)
        return result["ok"]

    def _pointer_on_main_close_button(self):
        # While this dialog holds the mouse grab, Tk never sees the main window's X.
        if _user32 is None or _dwmapi is None:
            return False
        try:
            main = _user32.GetAncestor(self.root.winfo_id(), 2)
        except (OSError, ctypes.ArgumentError, tk.TclError):
            return False
        if not main:
            return False
        point = wintypes.POINT()
        if not _user32.GetCursorPos(ctypes.byref(point)):
            return False
        hovered = _user32.WindowFromPoint(point)
        if not hovered or _user32.GetAncestor(hovered, 2) != main:
            return False
        window = wintypes.RECT()
        if not _user32.GetWindowRect(main, ctypes.byref(window)):
            return False
        bounds = wintypes.RECT()
        hr = _dwmapi.DwmGetWindowAttribute(main, 5, ctypes.byref(bounds), ctypes.sizeof(bounds))
        if hr != 0 or bounds.right <= bounds.left:
            return False
        third = max(1, (bounds.right - bounds.left) // 3)
        left = window.left + bounds.right - third + 2
        top = window.top + bounds.top
        right = window.left + bounds.right
        bottom = window.top + bounds.bottom
        return left <= point.x < right and top <= point.y < bottom

    def _dismiss_start_new_confirm(self):
        win = getattr(self, "_start_new_confirm", None)
        self._start_new_confirm = None
        if win is None:
            return
        try:
            win.grab_release()
        except tk.TclError:
            pass
        try:
            if win.winfo_exists():
                win.destroy()
        except tk.TclError:
            pass

    def confirm_start_new_run_from_tab(self):
        win = tk.Toplevel(self.root)
        win.title("Start new run")
        win.transient(self.root)
        win.grab_set()
        win.resizable(False, False)
        self.apply_theme(win)
        ttk.Label(
            win,
            text="Start a new run from this tab? The removed tabs will be saved as its own run",
            font=("Segoe UI", 12),
            wraplength=360,
            justify="left",
        ).pack(padx=24, pady=(18, 12))
        buttons = ttk.Frame(win)
        buttons.pack(pady=(0, 16))
        result = {"ok": False, "quit": False}
        self._start_new_confirm = win
        poll = {"id": None, "armed": False}

        def dismiss():
            if poll["id"] is not None:
                try:
                    win.after_cancel(poll["id"])
                except tk.TclError:
                    pass
                poll["id"] = None
            self._dismiss_start_new_confirm()

        def yes():
            result["ok"] = True
            dismiss()

        def no():
            dismiss()

        def quit_as_no():
            if result["quit"] or result["ok"]:
                return
            result["quit"] = True
            dismiss()

        def watch_main_close():
            if result["quit"] or result["ok"]:
                return
            try:
                alive = win.winfo_exists()
            except tk.TclError:
                return
            if not alive:
                return
            down = False
            if _user32 is not None:
                down = bool(_user32.GetAsyncKeyState(0x01) & 0x8000)
            if not down:
                poll["armed"] = True
            elif poll["armed"] and self._pointer_on_main_close_button():
                quit_as_no()
                return
            try:
                poll["id"] = win.after(40, watch_main_close)
            except tk.TclError:
                poll["id"] = None

        ttk.Button(buttons, text="Yes", command=yes, width=8).pack(side="left", padx=6)
        ttk.Button(buttons, text="No", command=no, width=8).pack(side="left", padx=6)
        win.protocol("WM_DELETE_WINDOW", no)
        self.root.protocol("WM_DELETE_WINDOW", quit_as_no)
        self.make_buttons_mouse_only(win, allow_text=False)
        win.update_idletasks()
        x = self.root.winfo_rootx() + max((self.root.winfo_width() - win.winfo_width()) // 2, 0)
        y = self.root.winfo_rooty() + max((self.root.winfo_height() - win.winfo_height()) // 2, 0)
        win.geometry(f"+{x}+{y}")
        watch_main_close()
        try:
            self.root.wait_window(win)
        except tk.TclError:
            pass
        finally:
            self._start_new_confirm = None
            try:
                self.root.protocol("WM_DELETE_WINDOW", self.on_close)
            except tk.TclError:
                pass
        if result["quit"]:
            try:
                if self.root.winfo_exists():
                    self.on_close()
            except tk.TclError:
                pass
            return False
        return result["ok"]

    def on_session_action(self):
        if self.session_state == "running":
            if self.settings.get("ask_before_end", True) and not self.confirm_end_run():
                return
            self.stop_session()
        else:
            self.start_new_session()

    def current_tab_key(self):
        return self.preview_tab if self.preview_tab is not None else self.selected_tab

    def tab_keys(self):
        keys = []
        if self.settings.get("show_sheet_tab", False):
            keys.append("sheet")
        keys.extend(["latest", "avg"])
        keys.extend(str(i) for i in range(1, len(self.entries) + 1))
        return keys

    def should_show_waiting_box(self):
        return self.session_state == "running" and not self.entries and (self.last_data is None or not is_duty_entry(self.last_data))

    def _widget_in_tab(self, widget, wrapper):
        while widget is not None:
            if widget == wrapper:
                return True
            try:
                widget = widget.master
            except Exception:
                return False
        return False

    def _on_tab_leave(self, event, key, wrapper):
        try:
            under = wrapper.winfo_containing(event.x_root, event.y_root)
        except tk.TclError:
            under = None
        if self._widget_in_tab(under, wrapper):
            return
        self.end_preview(key)

    def update_waiting_box(self):
        colors = self.theme()
        show = self.should_show_waiting_box()
        if show:
            if self.waiting_box is None or not self.waiting_box.winfo_exists():
                wrapper = tk.Frame(self.tab_strip, bg=colors["tab_divider"])
                wrapper.pack(side="left", padx=0, pady=0, fill="y")
                self.waiting_box = tk.Label(wrapper, text="Run started. Waiting for duty report", padx=WAITING_BOX_PADX, pady=WAITING_BOX_PADY, font=("Segoe UI", 9, "normal"), relief="flat")
                self.waiting_box.pack(fill="both", expand=True, padx=(TAB_DIVIDER_WIDTH, 0), pady=0)
            else:
                wrapper = self.waiting_box.master
                if wrapper is not None:
                    wrapper.configure(bg=colors["tab_divider"])
            self.waiting_box.configure(bg=colors["tab_bg"], fg=colors["tab_fg"])
        elif self.waiting_box is not None:
            try:
                wrapper = self.waiting_box.master
                self.waiting_box.destroy()
                if wrapper is not None and wrapper != self.tab_strip:
                    wrapper.destroy()
            except tk.TclError:
                pass
            self.waiting_box = None

    def hide_tab_menu(self):
        if self.tab_menu is not None:
            try:
                self.tab_menu.destroy()
            except tk.TclError:
                pass
            self.tab_menu = None

    def _add_tab_menu_item(self, menu, text, command, enabled=True, last=False):
        colors = self.theme()
        normal_bg = colors["tab_active_bg"]
        hover_bg = "#5C5C5C"
        label = tk.Label(
            menu,
            text=text,
            bg=normal_bg,
            fg=colors["tab_fg"] if enabled else "#8A8A8A",
            padx=DELETE_MENU_PADX,
            pady=DELETE_MENU_PADY,
            font=("Segoe UI", 9),
            cursor="hand2" if enabled else "arrow",
        )
        bottom = DELETE_MENU_BORDER if last else 0
        label.pack(fill="x", padx=DELETE_MENU_BORDER, pady=(DELETE_MENU_BORDER, bottom))
        if not enabled:
            return label
        label.bind("<Button-1>", lambda _e: command())
        label.bind("<Enter>", lambda _e, w=label: w.configure(bg=hover_bg))
        label.bind("<Leave>", lambda _e, w=label: w.configure(bg=normal_bg))
        return label

    def show_tab_menu(self, event, key):
        self.hide_tab_menu()
        if key in ("latest", "avg", "sheet"):
            return
        colors = self.theme()
        menu = tk.Toplevel(self.root)
        menu.wm_overrideredirect(True)
        menu.wm_attributes("-topmost", True)
        menu.configure(bg=colors["border"])
        run_still_open = self.session_state == "running"
        self._add_tab_menu_item(menu, "delete entry", lambda k=key: self.delete_entry(k))
        self._add_tab_menu_item(
            menu,
            "Add NA tab before this one",
            lambda k=key: self.add_na_tab_before(k),
            enabled=run_still_open,
        )
        # Grey and unclickable on tab 1, and on every leftover tab after end run
        # has already saved this run. A new duty report starts a fresh run.
        self._add_tab_menu_item(
            menu,
            "start new run from this tab",
            lambda k=key: self.start_new_run_from_tab(k),
            enabled=run_still_open and key != "1",
            last=True,
        )
        menu.bind("<FocusOut>", lambda _e: self.hide_tab_menu())
        menu.bind("<Escape>", lambda _e: self.hide_tab_menu())
        self.root.bind("<Button-1>", self._on_root_click_close_menu, add="+")
        menu.geometry(f"+{event.x_root}+{event.y_root}")
        menu.focus_set()
        self.tab_menu = menu

    def _on_root_click_close_menu(self, _event=None):
        self.hide_tab_menu()

    def delete_entry(self, key):
        self.hide_tab_menu()
        try:
            index = int(key) - 1
        except ValueError:
            return
        if not (0 <= index < len(self.entries)):
            return
        previous_first = self.entries[0]
        entry = self.entries.pop(index)
        self.deleted_stack.append((index, entry))
        if self.entries and self.entries[0] is not previous_first:
            show_ww_tab1_seconds(self.entries[0])
        keys = self.tab_keys()
        if self.selected_tab == key or self.selected_tab not in keys:
            self.selected_tab = "latest"
        if self.preview_tab not in keys:
            self.preview_tab = None
        self.update_undo_button()
        self._refresh_running_ww_forage()
        self.refresh_tabs()
        self.render_current_tab()

    def start_new_run_from_tab(self, key):
        self.hide_tab_menu()
        try:
            index = int(key) - 1
        except ValueError:
            return
        if not (0 <= index < len(self.entries)):
            return
        if not self.confirm_start_new_run_from_tab():
            return
        # Tabs already saved by end run must not be saved again.
        if self.session_state != "running" or index <= 0:
            return
        removed = self.entries[:index]
        kept = self.entries[index:]
        previous_first = self.entries[0]
        self.remember_finished_run(removed)
        self.entries = kept
        if self.entries and self.entries[0] is not previous_first:
            show_ww_tab1_seconds(self.entries[0])
        self.deleted_stack = []
        self.selected_tab = "1"
        self.preview_tab = None
        self.update_undo_button()
        self._refresh_running_ww_forage()
        self.refresh_tabs()
        self.render_current_tab()

    def undo_delete(self):
        if not self.deleted_stack:
            return
        index, entry = self.deleted_stack.pop()
        index = min(max(index, 0), len(self.entries))
        previous_first = self.entries[0] if self.entries else None
        self.entries.insert(index, entry)
        if previous_first is not None and self.entries[0] is not previous_first:
            restore_ww_full_seconds(previous_first)
        if self.entries[0] is not entry:
            restore_ww_full_seconds(entry)
        self.selected_tab = str(index + 1)
        self.preview_tab = None
        self.update_undo_button()
        self._refresh_running_ww_forage()
        self.refresh_tabs()
        self.render_current_tab()

    def entry_has_identical_neighbor(self, index):
        if not (0 <= index < len(self.entries)):
            return False
        current = self.entries[index]
        if index > 0 and self.entries[index - 1] == current:
            return True
        if index + 1 < len(self.entries) and self.entries[index + 1] == current:
            return True
        return False

    def hide_identical_tip(self):
        tip = getattr(self, "identical_tip", None)
        if tip is not None:
            try:
                tip.destroy()
            except tk.TclError:
                pass
            self.identical_tip = None

    def show_identical_tip(self, event):
        self.hide_identical_tip()
        tip = tk.Toplevel(self.root)
        tip.wm_overrideredirect(True)
        tip.wm_attributes("-topmost", True)
        label = tk.Label(
            tip,
            text=IDENTICAL_TIP_TEXT,
            bg="#222222",
            fg="#FFFFFF",
            relief="solid",
            borderwidth=1,
            padx=WARNING_TOOLTIP_PADX,
            pady=WARNING_TOOLTIP_PADY,
            font=("Segoe UI", 9),
            wraplength=WARNING_TOOLTIP_WRAP,
            justify="left",
        )
        label.pack()
        tip.update_idletasks()
        tip.geometry(f"+{event.x_root + 8}+{event.y_root + 14}")
        self.identical_tip = tip

    def refresh_tabs(self):
        self.hide_tab_menu()
        self.hide_identical_tip()
        for child in self.tab_strip.winfo_children():
            child.destroy()
        self.tab_buttons = {}
        self.waiting_box = None
        colors = self.theme()
        self.tab_strip.configure(bg=colors["tab_strip"])
        keys = self.tab_keys()
        if self.selected_tab not in keys:
            self.selected_tab = "latest"
        if self.preview_tab is not None and self.preview_tab not in keys:
            self.preview_tab = None
        for key in keys:
            pad_x = TAB_PADX_NAMED if key in ("latest", "avg", "sheet") else TAB_PADX_NUMBERED
            wrapper = tk.Frame(self.tab_strip, bg=colors["tab_divider"], cursor="hand2")
            wrapper.pack(side="left", padx=0, pady=0, fill="y")
            identical = False
            if key not in ("latest", "avg", "sheet"):
                try:
                    identical = self.entry_has_identical_neighbor(int(key) - 1)
                except ValueError:
                    identical = False
            if identical:
                bar = tk.Frame(
                    wrapper,
                    bg=IDENTICAL_BAR_COLOR,
                    height=IDENTICAL_BAR_HEIGHT,
                    cursor="hand2",
                )
                bar.pack(side="bottom", fill="x")
                bar.pack_propagate(False)
                bar.bind("<Enter>", self.show_identical_tip)
                bar.bind("<Leave>", lambda _e: self.hide_identical_tip())
            btn = tk.Label(wrapper, text=key, padx=pad_x, pady=TAB_PADY, cursor="hand2")
            btn.pack(fill="both", expand=True, padx=(TAB_DIVIDER_WIDTH, 0), pady=0)
            wrapper.bind("<Button-1>", lambda _e, k=key: self.select_tab(k))
            wrapper.bind("<Button-3>", lambda e, k=key: self.show_tab_menu(e, k))
            wrapper.bind("<Enter>", lambda _e, k=key: self.preview_tab_view(k))
            wrapper.bind("<Leave>", lambda e, k=key, w=wrapper: self._on_tab_leave(e, k, w))
            btn.bind("<Button-1>", lambda _e, k=key: self.select_tab(k))
            btn.bind("<Button-3>", lambda e, k=key: self.show_tab_menu(e, k))
            btn.bind("<Enter>", lambda _e, k=key: self.preview_tab_view(k))
            btn.bind("<Leave>", lambda e, k=key, w=wrapper: self._on_tab_leave(e, k, w))
            self.tab_buttons[key] = btn
        self.update_tab_styles()
        self.update_waiting_box()

    def update_tab_styles(self):
        colors = self.theme()
        for key, btn in self.tab_buttons.items():
            is_selected = key == self.selected_tab
            is_preview = key == self.preview_tab and key != self.selected_tab
            if is_selected:
                bg, font, relief = colors["tab_active_bg"], ("Segoe UI", 10, "bold"), "ridge"
            elif is_preview:
                bg, font, relief = colors["tab_hover_bg"], ("Segoe UI", 10, "normal"), "flat"
            else:
                bg, font, relief = colors["tab_bg"], ("Segoe UI", 10, "normal"), "flat"
            btn.configure(bg=bg, fg=colors["tab_fg"], relief=relief, font=font)
            parent = btn.master
            if parent is not None:
                parent.configure(bg=colors["tab_divider"])

    def select_tab(self, key):
        self.hide_tab_menu()
        self.selected_tab = key
        self.preview_tab = None
        self.update_tab_styles()
        self.render_current_tab()

    def preview_tab_view(self, key):
        if self.preview_tab == key:
            return
        self.preview_tab = key
        self.update_tab_styles()
        self.render_current_tab()

    def end_preview(self, key):
        if self.preview_tab == key:
            self.preview_tab = None
            self.update_tab_styles()
            self.render_current_tab()

    def update_warning_icon(self, text, allow_split=True):
        n = getattr(self, "_full_output_count", None)
        if n is None:
            n = len(str(text or ""))
        self.warning_icon.set_active(n > PASTE_LIMIT)

    def _color_hex(self, option):
        red, green, blue = self.output.winfo_rgb(self.output.cget(option))
        return f"#{red // 256:02x}{green // 256:02x}{blue // 256:02x}"

    def _remember_selection_colors(self):
        if getattr(self, "_ypp_sel_bg", None):
            return
        try:
            self._ypp_sel_bg = self._color_hex("selectbackground")
            self._ypp_sel_fg = self._color_hex("selectforeground")
        except tk.TclError:
            self._ypp_sel_bg, self._ypp_sel_fg = "#0078D7", "#FFFFFF"

    def _sync_native_selection_colors(self):
        # Each report line is one image. The text widget's own selection
        # cannot paint inside that image, so it fills the empty space after
        # the line instead. Keep that fill the same color as the page.
        self._remember_selection_colors()
        colors = self.theme()
        if self._uses_pp_font():
            shown_bg = colors["text_bg"]
            shown_fg = colors["text_fg"]
        else:
            shown_bg = self._ypp_sel_bg
            shown_fg = self._ypp_sel_fg
        try:
            self.output.configure(selectbackground=shown_bg, selectforeground=shown_fg)
        except tk.TclError:
            return
        if self._uses_pp_font():
            self._drop_native_selection()

    def _drop_native_selection(self):
        try:
            if self.output.tag_ranges("sel"):
                self.output.tag_remove("sel", "1.0", "end")
        except tk.TclError:
            pass

    def _ypp_colors(self):
        colors = self.theme()
        fg = colors["text_fg"]
        bg = colors["text_bg"]
        self._remember_selection_colors()
        return fg, bg, self._ypp_sel_fg, self._ypp_sel_bg

    def _ypp_line_select(self, index):
        anchor = self._ypp_anchor
        head = self._ypp_head
        lines = self._ypp_lines or []
        if anchor is None or head is None or anchor == head or not lines:
            return None
        (line1, col1), (line2, col2) = (anchor, head) if anchor < head else (head, anchor)
        if index < line1 or index > line2 or index >= len(lines):
            return None
        start = col1 if index == line1 else 0
        end = col2 if index == line2 else len(lines[index])
        if start >= end:
            return None
        return (start, end)

    def _ypp_paint(self, indexes):
        if not self._ypp_lines:
            return
        fg, bg, sel_fg, sel_bg = self._ypp_colors()
        for index in indexes:
            if index < 0 or index >= len(self._ypp_lines):
                continue
            img = ypp_line_image(
                self._ypp_lines[index],
                fg,
                bg,
                select=self._ypp_line_select(index),
                sel_fg=sel_fg,
                sel_bg=sel_bg,
            )
            self._ypp_images[index] = img
            try:
                self.output.image_configure(f"{index + 1}.0", image=img)
            except tk.TclError:
                pass

    def _ypp_selection_lines(self, anchor, head):
        if anchor is None or head is None or anchor == head:
            return set()
        line1 = anchor[0] if anchor < head else head[0]
        line2 = head[0] if anchor < head else anchor[0]
        return set(range(line1, line2 + 1))

    def _ypp_move_selection(self, head, anchor=None):
        new_anchor = self._ypp_anchor if anchor is None else anchor
        if head == self._ypp_head and new_anchor == self._ypp_anchor:
            return
        old = self._ypp_selection_lines(self._ypp_anchor, self._ypp_head)
        self._ypp_anchor = new_anchor
        self._ypp_head = head
        new = self._ypp_selection_lines(self._ypp_anchor, self._ypp_head)
        self._drop_native_selection()
        self._ypp_paint(old | new)
        self.update_selection_count()
        self._ypp_place_caret()

    def _ypp_hit(self, event):
        lines = self._ypp_lines or []
        if not lines:
            return (0, 0)
        try:
            mark = self.output.index(f"@{event.x},{event.y}")
        except tk.TclError:
            return (0, 0)
        line = int(str(mark).split(".")[0]) - 1
        line = max(0, min(line, len(lines) - 1))
        bbox = self.output.bbox(f"{line + 1}.0")
        if not bbox:
            col = len(lines[line]) if event.x > 20 else 0
            return (line, col)
        return (line, ypp_boundary(self._ypp_spans[line], event.x - bbox[0]))

    def _ypp_selected_text(self):
        return ypp_selected_text(self._ypp_lines or [], self._ypp_anchor, self._ypp_head)

    def _click_in_report(self, widget):
        output = getattr(self, "output", None)
        if output is None or widget is None:
            return False
        vbar = getattr(output, "vbar", None)
        current = widget
        while current is not None:
            if current == output or current == vbar:
                return True
            current = getattr(current, "master", None)
        return False

    def _clear_report_selection(self):
        if self._uses_pp_font():
            head = self._ypp_head
            anchor = self._ypp_anchor
            if head is not None and anchor is not None and anchor != head:
                self._ypp_move_selection(head, anchor=head)
            return
        try:
            if self.output.tag_ranges("sel"):
                self.output.tag_remove("sel", "1.0", "end")
                self.update_selection_count()
        except tk.TclError:
            pass

    def _on_outside_report_click(self, event):
        if self._click_in_report(event.widget):
            return
        self._clear_report_selection()

    def _ypp_on_press(self, event):
        if not self._uses_pp_font():
            return
        try:
            self.output.focus_set()
        except tk.TclError:
            pass
        if not self._ypp_lines:
            self._ypp_lines = [""]
            self._ypp_anchor = (0, 0)
            self._ypp_head = (0, 0)
            self._ypp_refill(keep_scroll=False)
            self._ypp_wake_caret()
            return "break"
        self._ypp_goal_x = None
        self._drop_native_selection()
        pos = self._ypp_hit(event)
        if event.state & 0x0001 and self._ypp_anchor is not None:
            self._ypp_move_selection(pos)
        else:
            self._ypp_move_selection(pos, anchor=pos)
        self._ypp_wake_caret()
        return "break"

    def _ypp_on_drag(self, event):
        if not self._uses_pp_font():
            return
        if self._ypp_anchor is None or not self._ypp_lines:
            return "break"
        height = self.output.winfo_height()
        width = self.output.winfo_width()
        scrolled = False
        if event.y < 0:
            self.output.yview_scroll(-1, "units")
            scrolled = True
        elif event.y > height:
            self.output.yview_scroll(1, "units")
            scrolled = True
        if event.x < 0:
            self.output.xview_scroll(-2, "units")
            scrolled = True
        elif event.x > width:
            self.output.xview_scroll(2, "units")
            scrolled = True
        if scrolled:
            self.output.update_idletasks()
        self._ypp_move_selection(self._ypp_hit(event))
        return "break"

    def _ypp_on_double(self, event):
        if not self._uses_pp_font():
            return
        if not self._ypp_lines:
            return "break"
        line, col = self._ypp_hit(event)
        start, end = ypp_word_span(self._ypp_lines[line], col)
        self._ypp_move_selection((line, end), anchor=(line, start))
        return "break"

    def _ypp_on_triple(self, event):
        if not self._uses_pp_font():
            return
        if not self._ypp_lines:
            return "break"
        line, _col = self._ypp_hit(event)
        self._ypp_move_selection((line, len(self._ypp_lines[line])), anchor=(line, 0))
        return "break"

    def _ypp_select_all(self, _event=None):
        if not self._uses_pp_font():
            return
        if not self._ypp_lines:
            return "break"
        last = len(self._ypp_lines) - 1
        self._ypp_move_selection((last, len(self._ypp_lines[last])), anchor=(0, 0))
        return "break"

    def _ypp_copy_selection(self, _event=None):
        if not self._uses_pp_font():
            return
        text = self._ypp_selected_text()
        if text:
            self._put_clipboard(text)
        return "break"

    def _ypp_sync_plain(self):
        self._ypp_spans = [ypp_line_layout(line) for line in self._ypp_lines]
        self._output_plain = "\n".join(self._ypp_lines)

    def _ypp_refill(self, keep_scroll=True):
        y_pos = x_pos = None
        if keep_scroll:
            try:
                y_pos = self.output.yview()[0]
                x_pos = self.output.xview()[0]
            except tk.TclError:
                y_pos = None
        self._ypp_sync_plain()
        self.output.delete("1.0", "end")
        self._ypp_images = []
        if self._ypp_lines:
            fg, bg, sel_fg, sel_bg = self._ypp_colors()
            for index, line in enumerate(self._ypp_lines):
                if index:
                    self.output.insert("end", "\n")
                img = ypp_line_image(
                    line,
                    fg,
                    bg,
                    select=self._ypp_line_select(index),
                    sel_fg=sel_fg,
                    sel_bg=sel_bg,
                )
                self._ypp_images.append(img)
                self.output.image_create("end", image=img, align="center")
        if y_pos is not None:
            try:
                self.output.yview_moveto(y_pos)
                self.output.xview_moveto(x_pos)
            except tk.TclError:
                pass
        self._ypp_place_caret()

    def _ypp_ensure_caret(self):
        if not self._ypp_lines:
            self._ypp_lines = [""]
            self._ypp_anchor = (0, 0)
            self._ypp_head = (0, 0)
            self._ypp_refill(keep_scroll=False)
            return
        if self._ypp_head is None:
            last = len(self._ypp_lines) - 1
            self._ypp_anchor = (last, len(self._ypp_lines[last]))
            self._ypp_head = self._ypp_anchor

    def _ypp_delete_span(self):
        anchor = self._ypp_anchor
        head = self._ypp_head
        if anchor is None or head is None or anchor == head:
            return
        (line1, col1), (line2, col2) = (anchor, head) if anchor < head else (head, anchor)
        if line1 == line2:
            text = self._ypp_lines[line1]
            self._ypp_lines[line1] = text[:col1] + text[col2:]
            self._ypp_anchor = self._ypp_head = (line1, col1)
            self._ypp_sync_plain()
            self._ypp_paint([line1])
            return
        merged = self._ypp_lines[line1][:col1] + self._ypp_lines[line2][col2:]
        self._ypp_lines[line1:line2 + 1] = [merged]
        self._ypp_anchor = self._ypp_head = (line1, col1)
        self._ypp_refill()

    def _ypp_insert_text(self, chunk):
        self._ypp_ensure_caret()
        if self._ypp_anchor != self._ypp_head:
            self._ypp_delete_span()
        chunk = str(chunk).replace("\r\n", "\n").replace("\r", "\n")
        if chunk:
            line, col = self._ypp_head
            parts = chunk.split("\n")
            current = self._ypp_lines[line]
            prefix, suffix = current[:col], current[col:]
            if len(parts) == 1:
                self._ypp_lines[line] = prefix + parts[0] + suffix
                pos = (line, col + len(parts[0]))
                self._ypp_anchor = self._ypp_head = pos
                self._ypp_sync_plain()
                self._ypp_paint([line])
            else:
                built = [prefix + parts[0], *parts[1:-1], parts[-1] + suffix]
                self._ypp_lines[line:line + 1] = built
                self._ypp_anchor = self._ypp_head = (line + len(parts) - 1, len(parts[-1]))
                self._ypp_refill()
        self._ypp_goal_x = None
        self._ypp_reveal(self._ypp_head[0])
        self._ypp_wake_caret()
        self.update_selection_count()

    def _ypp_backspace(self):
        self._ypp_ensure_caret()
        if self._ypp_anchor != self._ypp_head:
            self._ypp_delete_span()
        else:
            line, col = self._ypp_head
            if col > 0:
                text = self._ypp_lines[line]
                self._ypp_lines[line] = text[:col - 1] + text[col:]
                self._ypp_anchor = self._ypp_head = (line, col - 1)
                self._ypp_sync_plain()
                self._ypp_paint([line])
            elif line > 0:
                col = len(self._ypp_lines[line - 1])
                self._ypp_lines[line - 1] = self._ypp_lines[line - 1] + self._ypp_lines[line]
                del self._ypp_lines[line]
                self._ypp_anchor = self._ypp_head = (line - 1, col)
                self._ypp_refill()
        self._ypp_goal_x = None
        self._ypp_reveal(self._ypp_head[0])
        self._ypp_wake_caret()
        self.update_selection_count()

    def _ypp_delete_forward(self):
        self._ypp_ensure_caret()
        if self._ypp_anchor != self._ypp_head:
            self._ypp_delete_span()
        else:
            line, col = self._ypp_head
            text = self._ypp_lines[line]
            if col < len(text):
                self._ypp_lines[line] = text[:col] + text[col + 1:]
                self._ypp_sync_plain()
                self._ypp_paint([line])
            elif line + 1 < len(self._ypp_lines):
                self._ypp_lines[line] = text + self._ypp_lines[line + 1]
                del self._ypp_lines[line + 1]
                self._ypp_refill()
        self._ypp_goal_x = None
        self._ypp_reveal(self._ypp_head[0])
        self._ypp_wake_caret()
        self.update_selection_count()

    def _ypp_x_of(self, line, col):
        spans = self._ypp_spans[line] if line < len(self._ypp_spans) else []
        if not spans or col <= 0:
            return 0
        if col >= len(spans):
            return spans[-1][1]
        return spans[col][0]

    def _ypp_move_caret(self, line, col, select=False, keep_goal=False):
        if not self._ypp_lines:
            return
        line = max(0, min(line, len(self._ypp_lines) - 1))
        col = max(0, min(col, len(self._ypp_lines[line])))
        if not keep_goal:
            self._ypp_goal_x = None
        pos = (line, col)
        if select and self._ypp_anchor is not None:
            self._ypp_move_selection(pos)
        else:
            self._ypp_move_selection(pos, anchor=pos)
        self._ypp_reveal(line)
        self._ypp_wake_caret()

    def _ypp_step_horizontal(self, direction, select, word):
        self._ypp_ensure_caret()
        line, col = self._ypp_head
        if (
            not select
            and self._ypp_anchor is not None
            and self._ypp_anchor != self._ypp_head
        ):
            edge = max(self._ypp_anchor, self._ypp_head) if direction > 0 else min(self._ypp_anchor, self._ypp_head)
            if not word:
                self._ypp_move_caret(edge[0], edge[1])
                return
            line, col = edge
        text = self._ypp_lines[line]
        if word and direction < 0:
            if col == 0 and line > 0:
                line -= 1
                col = len(self._ypp_lines[line])
            else:
                while col > 0 and text[col - 1].isspace():
                    col -= 1
                while col > 0 and not text[col - 1].isspace():
                    col -= 1
        elif word and direction > 0:
            if col >= len(text) and line + 1 < len(self._ypp_lines):
                line += 1
                col = 0
            else:
                while col < len(text) and not text[col].isspace():
                    col += 1
                while col < len(text) and text[col].isspace():
                    col += 1
        elif direction < 0:
            if col > 0:
                col -= 1
            elif line > 0:
                line -= 1
                col = len(self._ypp_lines[line])
        elif col < len(text):
            col += 1
        elif line + 1 < len(self._ypp_lines):
            line += 1
            col = 0
        self._ypp_move_caret(line, col, select=select)

    def _ypp_step_vertical(self, direction, select):
        self._ypp_ensure_caret()
        line, col = self._ypp_head
        if self._ypp_goal_x is None:
            self._ypp_goal_x = self._ypp_x_of(line, col)
        line = max(0, min(len(self._ypp_lines) - 1, line + direction))
        self._ypp_move_caret(line, ypp_boundary(self._ypp_spans[line], self._ypp_goal_x), select=select, keep_goal=True)

    def _ypp_on_key(self, event):
        if not self._uses_pp_font():
            return
        sym = event.keysym
        shift = bool(event.state & 0x0001)
        control = bool(event.state & 0x0004)
        if control and sym.lower() == "v":
            return self._ypp_paste()
        if control and sym.lower() == "x":
            self._ypp_copy_selection()
            self._ypp_delete_span()
            self._ypp_wake_caret()
            self.update_selection_count()
            return "break"
        if sym == "Left":
            self._ypp_step_horizontal(-1, shift, control)
            return "break"
        if sym == "Right":
            self._ypp_step_horizontal(1, shift, control)
            return "break"
        if sym == "Up":
            self._ypp_step_vertical(-1, shift)
            return "break"
        if sym == "Down":
            self._ypp_step_vertical(1, shift)
            return "break"
        if sym == "Home":
            self._ypp_ensure_caret()
            line, _col = self._ypp_head
            if control:
                self._ypp_move_caret(0, 0, select=shift)
            else:
                self._ypp_move_caret(line, 0, select=shift)
            return "break"
        if sym == "End":
            self._ypp_ensure_caret()
            line, _col = self._ypp_head
            if control:
                last = len(self._ypp_lines) - 1
                self._ypp_move_caret(last, len(self._ypp_lines[last]), select=shift)
            else:
                self._ypp_move_caret(line, len(self._ypp_lines[line]), select=shift)
            return "break"
        if sym == "BackSpace":
            self._ypp_backspace()
            return "break"
        if sym == "Delete":
            self._ypp_delete_forward()
            return "break"
        if sym == "Return":
            self._ypp_insert_text("\n")
            return "break"
        if sym == "Tab":
            self._ypp_insert_text("\t")
            return "break"
        if control or (event.state & 0x20000):
            return "break"
        if event.char and event.char.isprintable():
            self._ypp_insert_text(event.char)
        return "break"

    def _ypp_paste(self, _event=None):
        if not self._uses_pp_font():
            return
        text = ""
        try:
            text = self.output.clipboard_get()
        except tk.TclError:
            try:
                text = clipboard_paste()
            except Exception:
                text = ""
        if text:
            self._ypp_insert_text(text)
        return "break"

    def _ypp_caret_xy(self):
        if self._ypp_head is None or not self._ypp_lines or self._ypp_anchor != self._ypp_head:
            return None
        line, col = self._ypp_head
        if line < 0 or line >= len(self._ypp_lines):
            return None
        try:
            bbox = self.output.bbox(f"{line + 1}.0")
        except tk.TclError:
            return None
        if not bbox:
            return None
        x = self._ypp_x_of(line, col)
        return bbox[0] + x, bbox[1], bbox[3]

    def _ypp_event_on_output(self, event):
        class Point:
            pass
        point = Point()
        point.x = event.x + self._caret.winfo_x()
        point.y = event.y + self._caret.winfo_y()
        point.state = event.state
        return point

    def _ypp_caret_press(self, event):
        return self._ypp_on_press(self._ypp_event_on_output(event))

    def _ypp_caret_drag(self, event):
        return self._ypp_on_drag(self._ypp_event_on_output(event))

    def _ypp_place_caret(self):
        caret = getattr(self, "_caret", None)
        if caret is None:
            return
        spot = self._ypp_caret_xy() if self._ypp_caret_on else None
        if spot is None:
            caret.place_forget()
            return
        x, y, height = spot

        def edge(name):
            try:
                return int(str(self.output.cget(name)).split()[0] or 0)
            except (tk.TclError, TypeError, ValueError):
                return 0

        shift_x = edge("borderwidth") + edge("highlightthickness") + edge("padx")
        shift_y = edge("borderwidth") + edge("highlightthickness") + edge("pady")
        try:
            caret.configure(bg=self.theme()["text_fg"])
            caret.place(x=x - shift_x, y=y - shift_y, width=1, height=height)
            caret.lift()
        except tk.TclError:
            pass

    def _ypp_wake_caret(self):
        self._ypp_caret_on = True
        job = getattr(self, "_caret_job", None)
        if job is not None:
            try:
                self.output.after_cancel(job)
            except tk.TclError:
                pass
        try:
            self.output.update_idletasks()
        except tk.TclError:
            pass
        self._ypp_place_caret()
        try:
            self._caret_job = self.output.after(530, self._ypp_blink)
        except tk.TclError:
            self._caret_job = None

    def _ypp_blink(self):
        self._ypp_caret_on = not self._ypp_caret_on
        self._ypp_place_caret()
        try:
            self._caret_job = self.output.after(530, self._ypp_blink)
        except tk.TclError:
            self._caret_job = None

    def _ypp_reveal(self, line):
        try:
            self.output.see(f"{line + 1}.0")
            self.output.update_idletasks()
        except tk.TclError:
            pass

    def _ypp_yscroll(self, *args):
        try:
            self.output.vbar.set(*args)
        except tk.TclError:
            pass
        if self.na_text is not None:
            try:
                self.na_text.yview_moveto(args[0] if args else 0)
            except tk.TclError:
                pass
        self._ypp_place_caret()

    def update_selection_count(self, _event=None):
        total = self._unselected_output_count()
        if self._uses_pp_font():
            selected = self._ypp_selected_text()
        else:
            try:
                selected = self.output.get("sel.first", "sel.last")
            except tk.TclError:
                selected = ""
            if not getattr(self, "_output_is_split", False):
                try:
                    total = len(self.output.get("1.0", "end-1c"))
                except tk.TclError:
                    pass
        n = len(selected) if selected else total
        if n > 9999:
            n = 9999
        self.sel_count.set("" if n == 0 else str(n))

    def _unselected_output_count(self):
        if getattr(self, "_output_is_split", False):
            return int(getattr(self, "_full_output_count", 0) or 0)
        plain = getattr(self, "_output_plain", None)
        if plain is not None:
            return len(plain)
        try:
            return len(self.output.get("1.0", "end-1c"))
        except tk.TclError:
            return int(getattr(self, "_full_output_count", 0) or 0)

    def entries_for_tab(self, key):
        pairs = self.settings.get("name_conversions") or []
        if key == "sheet":
            if self.settings.get("convert_on_sheet_tab"):
                return converted_entries(self.entries, pairs)
            return self.entries
        if self.settings.get("convert_on_normal_tabs"):
            return converted_entries(self.entries, pairs)
        return self.entries

    def _should_show_na_toggles(self, key):
        if not self.settings.get("show_na_toggle", False):
            return False
        if key in ("avg", "sheet"):
            return False
        if key == "latest":
            if self.session_state == "running":
                return bool(self.entries)
            return is_duty_entry(self.last_data)
        try:
            int(key)
            return True
        except ValueError:
            return False

    def _list_scroll_fraction(self):
        try:
            return self.output.yview()[0]
        except tk.TclError:
            return None

    def _redraw_keeping_scroll(self):
        # Replacing the list text sends the scroll back to the top, and the
        # scrollbar callback does not always move the toggle column with it.
        self._keep_list_scroll = self._list_scroll_fraction()
        try:
            self.render_current_tab()
        finally:
            self._keep_list_scroll = None

    def _place_list_scroll(self, fraction):
        token = getattr(self, "_list_scroll_token", 0)

        def apply(expected=token, pos=fraction):
            if getattr(self, "_list_scroll_token", None) != expected:
                return
            try:
                if pos is not None:
                    self.output.yview_moveto(pos)
                if self.na_text is None:
                    return
                self.na_text.yview_moveto(self.output.yview()[0] if pos is None else pos)
            except tk.TclError:
                pass

        apply()
        try:
            self.root.after_idle(apply)
        except tk.TclError:
            pass

    def _toggle_na(self, entry, duty, name):
        if not isinstance(entry, dict):
            return
        flags = entry.setdefault("_na", {})
        key = (duty, name)
        flags[key] = not flags.get(key, False)
        self._redraw_keeping_scroll()

    def _toggle_dash(self, name):
        pairs = self.settings.get("name_conversions")
        group = linked_dash_names(name, pairs)
        lows = {item.lower() for item in group}
        if name_is_dashed(name, self.dashed_names, pairs):
            self.dashed_names = {
                item for item in self.dashed_names
                if str(item).strip().lower() not in lows
            }
        else:
            self.dashed_names.update(group)
        self._redraw_keeping_scroll()

    def render_current_tab(self):
        self._ensure_na_column()
        options = self.format_options()
        key = self.current_tab_key()
        text = ""
        pairs = self.settings.get("name_conversions") or []
        toggles = []
        toggle_kind = "na"
        if key == "sheet":
            text = format_sheet_entries(
                self.entries_for_tab("sheet"),
                self.settings.get("ocean", "Emerald"),
                self.settings.get("sheet_format", SHEET_FORMAT_BOTH),
                dashed_names=self.dashed_names,
                name_conversions=pairs,
                collect_toggles=toggles,
                include_ww_times=True,
                dnav_scores=self.settings.get("dnav_scores"),
            )
            toggle_kind = "dash"
        else:
            source = self.entries_for_tab(key)
            use_names = bool(self.settings.get("convert_on_normal_tabs"))
            if key == "latest":
                if self.session_state == "running":
                    if self.last_data is not None and not is_duty_entry(self.last_data):
                        shown = converted_entries([self.last_data], pairs) if use_names else [self.last_data]
                        text = format_entries(shown, options, through_index=0, avg_tab=False)
                    elif source:
                        text = format_entries(source, options, through_index=len(source) - 1, avg_tab=False, collect_toggles=toggles)
                elif self.last_data is not None:
                    # After end run the numbered tabs stay until the next run starts.
                    # Latest is a copy of one of those tabs, so its average has to
                    # use that same run of tabs, not the copied report by itself.
                    mirror_index = None
                    if is_duty_entry(self.last_data):
                        for i, entry in enumerate(self.entries):
                            if same_report(entry, self.last_data):
                                mirror_index = i
                    if mirror_index is not None and mirror_index < len(source):
                        text = format_entries(
                            source,
                            options,
                            through_index=mirror_index,
                            avg_tab=False,
                            collect_toggles=toggles,
                        )
                    else:
                        shown = converted_entries([self.last_data], pairs) if use_names else [self.last_data]
                        text = format_entries(
                            shown,
                            options,
                            through_index=0,
                            avg_tab=False,
                            collect_toggles=toggles if is_duty_entry(self.last_data) else None,
                        )
            elif key == "avg":
                text = format_entries(source, options, avg_tab=True, collect_toggles=toggles)
                toggle_kind = "dash"
            else:
                try:
                    index = int(key) - 1
                except ValueError:
                    index = -1
                if 0 <= index < len(source):
                    text = format_entries(source, options, through_index=index, avg_tab=False, collect_toggles=toggles)
        text = text or ""
        allow_split = key != "sheet"
        fray_number = self._fray_number_for_key(key)
        if toggle_kind == "dash":
            shown_toggles = toggles
        else:
            shown_toggles = toggles if self._should_show_na_toggles(key) else None
        self.set_output(
            text,
            allow_split=allow_split,
            toggles=shown_toggles,
            toggle_kind=toggle_kind,
            fray_number=fray_number,
        )
        self.sync_copy_buttons(text, key, fray_number)
        self.update_warning_icon(text, allow_split=allow_split)
        self.update_waiting_box()

    def _na_mark_image(self):
        img = getattr(self, "_na_mark_img", None)
        if img is not None:
            return img
        try:
            import base64
            import io
            from PIL import Image, ImageDraw, ImageFont
            font = ImageFont.truetype(r"C:\Windows\Fonts\consola.ttf", 12)
            face = Image.new("RGB", (14, 14), "#C0C0C0")
            draw = ImageDraw.Draw(face)
            bbox = draw.textbbox((0, 0), "NA", font=font)
            width = bbox[2] - bbox[0]
            height = bbox[3] - bbox[1]
            x = (14 - width) // 2 - bbox[0]
            y = (14 - height) // 2 - bbox[1]
            draw.text((x, y), "NA", fill="#000000", font=font)
            raw = io.BytesIO()
            face.save(raw, format="PNG")
            img = tk.PhotoImage(data=base64.b64encode(raw.getvalue()))
        except Exception:
            return None
        self._na_mark_img = img
        return img

    def _dash_mark_image(self):
        img = getattr(self, "_dash_mark_img", None)
        if img is None:
            img = tk.PhotoImage(width=12, height=6)
            img.put("#000000", to=(0, 0, 12, 6))
            self._dash_mark_img = img
        return img

    def _fray_number_for_key(self, key):
        if key in ("sheet", "avg"):
            return None
        if key == "latest":
            source = self.entries_for_tab("latest")
            if self.session_state == "running":
                if self.last_data is not None and not is_duty_entry(self.last_data):
                    return None
                if source:
                    return len(source)
                return None
            if self.last_data is not None and is_duty_entry(self.last_data):
                for index, entry in enumerate(self.entries):
                    if same_report(entry, self.last_data):
                        return index + 1
            return None
        try:
            number = int(key)
        except (TypeError, ValueError):
            return None
        if 1 <= number <= len(self.entries):
            return number
        return None

    def set_output(self, text, allow_split=True, toggles=None, toggle_kind="na", fray_number=None):
        keep_scroll = getattr(self, "_keep_list_scroll", None)
        self._list_scroll_token = getattr(self, "_list_scroll_token", 0) + 1
        source = text or ""
        self._full_output_count = len(source)
        split_on = bool(allow_split and self.settings.get("split_long_text", True))
        shown_fray = fray_number if allow_split else None
        self._output_is_split = bool(allow_split and clipboard_split_pieces(source, split_on, shown_fray))
        line_map = None
        if allow_split:
            line_map = na_line_map_after_split(source, split_on, shown_fray)
            text = split_long_text(source, split_on, shown_fray)
        else:
            text = source
        plain_header = _plain_fray_header(shown_fray)
        added_fray_line = bool(plain_header) and line_map is None and text.startswith(plain_header)
        self.output.delete("1.0", "end")
        self._output_plain = text or ""
        self._ypp_lines = text.split("\n") if text else []
        self._ypp_spans = [ypp_line_layout(line) for line in self._ypp_lines]
        self._ypp_anchor = None
        self._ypp_head = None
        self._ypp_images = []
        if self._uses_pp_font():
            if text:
                fg, bg, _sel_fg, _sel_bg = self._ypp_colors()
                for index, line in enumerate(self._ypp_lines):
                    if index:
                        self.output.insert("end", "\n")
                    img = ypp_line_image(line, fg, bg)
                    self._ypp_images.append(img)
                    self.output.image_create("end", image=img, align="center")
        else:
            self._ypp_lines = []
            self._ypp_spans = []
            if text:
                self.output.insert("1.0", text)
        self._clear_na_buttons()
        if self.na_text is not None:
            self.na_text.delete("1.0", "end")
            lines = text.split("\n") if text else []
            toggle_lines = {}
            if toggles:
                for ln, ent, duty, name in toggles:
                    if line_map is not None:
                        ln = line_map.get(ln)
                        if ln is None:
                            continue
                    elif added_fray_line:
                        ln += 1
                    toggle_lines[ln] = (ent, duty, name)
            # The list already has its first line, so each newline adds one more.
            # An extra newline makes this column taller and it scrolls ahead.
            if len(lines) > 1:
                self.na_text.insert("1.0", "\n" * (len(lines) - 1))
            for i in range(len(lines)):
                if i not in toggle_lines:
                    continue
                ent, duty, name = toggle_lines[i]
                if toggle_kind == "dash":
                    is_on = name_is_dashed(name, self.dashed_names, self.settings.get("name_conversions"))
                    label = "-" if is_on else " "
                    command = lambda n=name: self._toggle_dash(n)
                else:
                    is_on = _is_na(ent, duty, name)
                    label = "NA" if is_on else " "
                    command = lambda e=ent, d=duty, n=name: self._toggle_na(e, d, n)
                if self._uses_pp_font():
                    button_pad = {"pady": 0, "padx": 0, "highlightthickness": 0}
                    mark_size = 12
                else:
                    button_pad = {"pady": 2, "padx": 1}
                    mark_size = 14
                btn = tk.Button(
                    self.na_text,
                    text=label,
                    width=2,
                    height=0,
                    font=("Consolas", 7),
                    bd=1,
                    relief="raised",
                    bg="#C0C0C0",
                    fg="#000000",
                    activebackground="#B3B3B3",
                    activeforeground="#000000",
                    command=command,
                    takefocus=0,
                    **button_pad,
                )
                if toggle_kind == "dash" and is_on:
                    btn.configure(text="", image=self._dash_mark_image(), width=mark_size, height=mark_size)
                elif is_on:
                    na_img = self._na_mark_image()
                    if na_img is not None:
                        btn.configure(text="", image=na_img, width=mark_size, height=mark_size)
                self.na_text.window_create(f"{i + 1}.0", window=btn)
                self.na_buttons.append(btn)
        self._place_list_scroll(keep_scroll)
        self.update_selection_count()
        self._ypp_place_caret()

    def _tab_has_split_copy(self, key):
        if key == "latest":
            return True
        try:
            int(key)
        except (TypeError, ValueError):
            return False
        return True

    def sync_copy_buttons(self, source_text, key, fray_number=None):
        pieces = None
        if self._tab_has_split_copy(key):
            pieces = clipboard_split_pieces(
                source_text,
                bool(self.settings.get("split_long_text", True)),
                fray_number,
            )
            if key == "latest" or pieces:
                self._paste_pieces = pieces
        self._copy_pieces = pieces
        labels = copy_split_labels(len(pieces)) if pieces else None
        signature = ("split", tuple(labels)) if labels else ("single",)
        if signature == self._copy_part_signature:
            self.refresh_copy_border()
        else:
            self._copy_part_signature = signature
            self._rebuild_copy_buttons(labels)
        self.sync_paste_hook()

    def _clear_copy_parts(self):
        for frame in getattr(self, "_copy_part_frames", []):
            try:
                frame.destroy()
            except tk.TclError:
                pass
        self._copy_part_frames = []
        self._copy_part_buttons = []

    def _rebuild_copy_buttons(self, labels):
        self._clear_copy_parts()
        if not labels:
            if self.copy_btn.winfo_manager() != "pack":
                self.copy_btn.pack(fill="both", expand=True)
            self._paint_copy_slot()
            return
        if self.copy_btn.winfo_manager() == "pack":
            self.copy_btn.pack_forget()
        for index, label in enumerate(labels):
            frame = tk.Frame(self.copy_slot, bg=self.theme()["entry_bg"], bd=0, highlightthickness=0)
            button = ttk.Button(
                frame,
                text=label,
                style="Split.TButton",
                takefocus=0,
                command=lambda i=index: self.copy_split_piece(i),
            )
            button.pack(fill="both", expand=True)
            self._copy_part_frames.append(frame)
            self._copy_part_buttons.append(button)
        self._paint_copy_slot()
        self._place_copy_parts()
        self.refresh_copy_border()

    def _paint_copy_slot(self):
        color = self.theme()["tab_divider"] if self._copy_part_buttons else self.theme()["bg"]
        self.copy_slot.configure(bg=color)

    def _place_copy_parts(self):
        frames = getattr(self, "_copy_part_frames", None) or []
        if not frames:
            return
        try:
            height = int(self.copy_slot.cget("height"))
        except (tk.TclError, TypeError, ValueError):
            height = 0
        if height <= 1:
            height = max(self.copy_btn.winfo_reqheight(), 1)
        x = 0
        for frame, part in zip(frames, copy_part_widths(len(frames))):
            frame.place(x=x, y=0, width=part, height=height)
            x += part + TAB_DIVIDER_WIDTH

    def refresh_copy_border(self, current=None):
        frames = getattr(self, "_copy_part_frames", None) or []
        buttons = getattr(self, "_copy_part_buttons", None) or []
        pieces = self._copy_pieces or []
        index = None
        if frames and buttons and pieces:
            if current is None:
                try:
                    current = clipboard_paste()
                except Exception:
                    current = None
            if current is not None:
                index = clipboard_piece_index(current, pieces)
                if index is not None and index >= len(frames):
                    index = None
        idle = self.theme()["entry_bg"]
        for i, (frame, button) in enumerate(zip(frames, buttons)):
            active = i == index
            try:
                frame.configure(bg=COPY_SPLIT_BORDER if active else idle)
                button.pack_configure(padx=1 if active else 0, pady=1 if active else 0)
            except tk.TclError:
                return

    def _put_clipboard(self, text):
        try:
            stored = clipboard_copy_then_paste(text)
        except Exception:
            return
        self.set_by_us = stored
        self.last_seen = stored
        self._border_seen = stored
        self.refresh_copy_border(stored)
        self.sync_paste_hook()

    def copy_split_piece(self, index):
        pieces = self._copy_pieces or []
        if index < 0 or index >= len(pieces):
            return
        text = pieces[index]
        if not str(text).strip():
            return
        self._put_clipboard(text)

    def copy_output(self):
        if self._uses_pp_font():
            text = getattr(self, "_output_plain", None)
            if text is None:
                text = self.output.get("1.0", "end-1c")
        else:
            try:
                text = self.output.get("1.0", "end-1c")
            except tk.TclError:
                text = ""
        if not text.strip():
            return
        try:
            clipboard_copy(text)
        except Exception:
            return
        self.set_by_us = text
        self._border_seen = text
        self.refresh_copy_border(text)
        self.sync_paste_hook()

    def restore_settings_button(self):
        try:
            self.settings_btn.configure(text="Settings", command=self.open_settings)
        except tk.TclError:
            pass

    def close_settings_without_saving(self):
        win = self.settings_window
        if win is None:
            self.restore_settings_button()
            return
        try:
            if win.winfo_exists():
                win.destroy()
        except tk.TclError:
            pass
        self.restore_settings_button()

    def open_settings(self):
        existing = self.settings_window
        if existing is not None:
            try:
                if existing.winfo_exists():
                    existing.geometry(f"{SETTINGS_W}x{SETTINGS_H}")
                    existing.lift()
                    existing.focus_force()
                    return
            except tk.TclError:
                pass
        colors = self.theme()
        win = tk.Toplevel(self.root)
        self.settings_window = win
        win.title("Settings")
        win.geometry(f"{SETTINGS_W}x{SETTINGS_H}")
        self.apply_theme(win)

        def clear_settings_ref(_event=None):
            if self.settings_window is win:
                self.settings_window = None
            self.restore_settings_button()

        win.bind("<Destroy>", clear_settings_ref)
        self.settings_btn.configure(text="close settings", command=self.close_settings_without_saving)
        win.protocol("WM_DELETE_WINDOW", self.close_settings_without_saving)

        notebook = ttk.Notebook(win, takefocus=0)
        notebook.pack(fill="both", expand=True, padx=SETTINGS_PADX, pady=(SETTINGS_GAP_TOP, 0))
        for seq in ("<Left>", "<Right>", "<Up>", "<Down>", "<Control-Tab>", "<Shift-Control-Tab>"):
            notebook.bind(seq, lambda _e: "break")
            win.bind(seq, lambda _e: "break")

        tab_output = ttk.Frame(notebook, padding=(8, 10))
        tab_general = ttk.Frame(notebook, padding=(8, 10))
        tab_timer = ttk.Frame(notebook, padding=(8, 10))
        tab_timer_logs = ttk.Frame(notebook, padding=(8, 10))
        tab_spreadsheet = ttk.Frame(notebook, padding=(8, 10))
        tab_sound = ttk.Frame(notebook, padding=(8, 10))
        notebook.add(tab_timer, text="timer")
        notebook.add(tab_timer_logs, text="file path")
        notebook.add(tab_general, text="general")
        notebook.add(tab_output, text="output")
        notebook.add(tab_spreadsheet, text="spreadsheet")
        notebook.add(tab_sound, text="sound & alerts")

        def add_toggle_row(parent, label, widget_cls, gap=SETTINGS_GAP_ROW, **widget_kwargs):
            row = ttk.Frame(parent)
            row.pack(fill="x", pady=gap)
            ttk.Label(row, text=label).pack(side="left", padx=(0, SETTINGS_LABEL_TO_TOGGLE))
            widget = widget_cls(row, theme=colors, **widget_kwargs)
            widget.pack(side="left")
            return widget

        style_toggle = add_toggle_row(
            tab_output, "Text style:", TextStyleToggle,
            mode=self.settings.get("text_style", TEXT_STYLE_NOTEPAD),
        )
        spacing_toggle = add_toggle_row(
            tab_output, "Text spacing", TextSpacingToggle,
            mode=self.settings.get("text_spacing", TEXT_SPACING_PP),
        )
        spacing_toggle.set_text_style(style_toggle.mode)

        def on_text_style(mode):
            spacing_toggle.set_text_style(mode)

        style_toggle.command = on_text_style
        align_toggle = add_toggle_row(
            tab_output, "Names line up left or right", NamesAlignToggle,
            align=self.settings.get("names_align", DEFAULT_SETTINGS["names_align"]),
        )
        split_toggle = add_toggle_row(
            tab_output, "Split text longer than 240 characters", YesNoToggle,
            value=self.settings.get("split_long_text", True),
        )
        ttk.Label(tab_output, text="Print order (drag sideways to move)").pack(
            anchor="w", pady=(SETTINGS_GAP_ROW, SETTINGS_GAP_LABEL)
        )
        order_strip = ColumnOrderStrip(
            tab_output, order=self.settings.get("column_order", DEFAULT_COLUMN_ORDER), theme=colors
        )
        order_strip.pack(fill="x")
        step_toggle = add_toggle_row(
            tab_output, "After Ctrl+V, load the next split", YesNoToggle,
            value=self.settings.get("step_split_on_paste", True),
        )

        ask_toggle = add_toggle_row(
            tab_general, "Ask before ending a run", YesNoToggle,
            value=self.settings.get("ask_before_end", DEFAULT_SETTINGS["ask_before_end"]),
        )
        auto_toggle = add_toggle_row(
            tab_general, "Automatically start a new run after one ends", YesNoToggle,
            value=self.settings.get("auto_new_run", DEFAULT_SETTINGS["auto_new_run"]),
        )
        clipboard_toggle = add_toggle_row(
            tab_general, "Auto-convert Clipboard", YesNoToggle,
            value=self.settings.get("auto_convert_clipboard", DEFAULT_SETTINGS["auto_convert_clipboard"]),
        )
        size_toggle = add_toggle_row(
            tab_general, "Remember window size", YesNoToggle,
            value=self.settings.get("remember_window_size", DEFAULT_SETTINGS["remember_window_size"]),
        )

        start_row = ttk.Frame(tab_general)
        start_row.pack(fill="x", pady=SETTINGS_GAP_ROW)
        ttk.Label(start_row, text="Run the program when the computer is turned on").pack(
            side="left", padx=(0, SETTINGS_LABEL_TO_TOGGLE)
        )
        startup_on = is_run_on_startup() or bool(
            self.settings.get("run_on_startup", DEFAULT_SETTINGS["run_on_startup"])
        )
        startup_toggle = ToggleSwitch(start_row, value=startup_on, theme=colors)
        startup_toggle.pack(side="left")
        if winreg is None:
            ttk.Label(start_row, text="(Windows only)").pack(side="left", padx=(SETTINGS_LABEL_TO_TOGGLE, 0))

        welcome_toggle = add_toggle_row(
            tab_general, "Show welcome message", YesNoToggle,
            value=self.settings.get("show_startup_popup", DEFAULT_SETTINGS["show_startup_popup"]),
        )

        timer_only_row = ttk.Frame(tab_timer)
        timer_only_row.pack(fill="x", pady=SETTINGS_GAP_TIMER_ROW)
        ttk.Label(timer_only_row, text="Timer only mode").pack(side="left", padx=(0, SETTINGS_LABEL_TO_TOGGLE))
        timer_only_warning = tk.Label(
            timer_only_row,
            text="The counter, tabs, output, and clipboard conversion are turned off.",
            fg="#FF3B30",
            bg=colors["bg"],
            justify="left",
            wraplength=210,
            font=("Segoe UI", 9),
        )

        def sync_timer_only_warning(value):
            if value:
                timer_only_warning.pack(side="left", padx=(8, 0))
            else:
                timer_only_warning.pack_forget()

        timer_only_toggle = YesNoToggle(
            timer_only_row,
            theme=colors,
            value=self.settings.get("timer_only_mode", False),
            command=sync_timer_only_warning,
        )
        timer_only_toggle.pack(side="left")
        sync_timer_only_warning(timer_only_toggle.value)

        format_toggle = add_toggle_row(
            tab_timer, "Timer format", TimerFormatToggle,
            gap=SETTINGS_GAP_TIMER_ROW,
            mode=self.settings.get("timer_format", DEFAULT_SETTINGS["timer_format"]),
        )
        timer_toggle = add_toggle_row(
            tab_timer, "Hide timer?", TimerVisibilityToggle,
            gap=SETTINGS_GAP_TIMER_ROW,
            mode=self.settings.get("timer_visibility", TIMER_VIS_SHOW),
        )
        count_toggle = add_toggle_row(
            tab_timer, "Count up or down", CountToggle,
            gap=SETTINGS_GAP_TIMER_ROW,
            direction=self.settings.get("forage_count", DEFAULT_SETTINGS["forage_count"]),
        )

        low_time_block = ttk.Frame(tab_timer)
        low_time_block.pack(fill="x", pady=(8, SETTINGS_GAP_TIMER_ROW))
        ttk.Label(low_time_block, text="Timer turns red when low on time").pack(anchor="w")
        low_time_row = ttk.Frame(low_time_block)
        low_time_row.pack(fill="x", pady=(2, 0))
        low_time_readout = tk.StringVar(value="off")
        low_time_scale = ttk.Scale(low_time_row, from_=0, to=TIMER_LOW_MAX_SECONDS, orient="horizontal")
        low_time_snapping = {"on": False}

        def show_low_time(raw):
            if low_time_snapping["on"]:
                return
            snapped = normalize_timer_low_seconds(round(float(raw)))
            low_time_readout.set(timer_low_seconds_label(snapped))
            if abs(float(low_time_scale.get()) - snapped) > 0.001:
                low_time_snapping["on"] = True
                try:
                    low_time_scale.set(snapped)
                finally:
                    low_time_snapping["on"] = False

        ttk.Label(low_time_row, textvariable=low_time_readout, width=11, anchor="e").pack(side="right")
        low_time_scale.pack(side="left", fill="x", expand=True, padx=(0, 8))
        low_time_scale.configure(command=show_low_time)
        low_time_scale.bind("<ButtonRelease-1>", lambda _event: show_low_time(low_time_scale.get()))
        low_time_scale.set(normalize_timer_low_seconds(self.settings.get("timer_low_seconds", 0)))

        def add_timer_button_row(label, image, shown=None, widget_cls=ShowHideToggle, parent=None, **widget_kwargs):
            row = ttk.Frame(tab_timer if parent is None else parent)
            row.pack(fill="x", pady=SETTINGS_GAP_TIMER_ROW)
            ttk.Label(row, text=label).pack(side="left", padx=(0, SETTINGS_TIMER_BUTTON_GAP))
            tk.Label(row, image=image, bg=colors["bg"], bd=0, highlightthickness=0).pack(
                side="left", padx=(0, SETTINGS_TIMER_BUTTON_GAP), pady=1
            )
            if shown is not None:
                widget_kwargs["value"] = shown
            toggle = widget_cls(row, theme=colors, **widget_kwargs)
            toggle.pack(side="left")
            return toggle

        plank_button_toggle = add_timer_button_row(
            "Show Plank-swabbie button",
            self._plank_img,
            self.settings.get("show_plank_button", False),
        )
        rumble_button_toggle = add_timer_button_row(
            "Show rumble timer button:",
            self._rumble_img,
            self.settings.get("show_rumble_button", False),
        )

        ttk.Label(
            tab_timer_logs,
            text="The timer looks at your chat log so it knows when to start.\nChoose at least 1 chat log file.",
            justify="left",
        ).pack(anchor="w", pady=(SETTINGS_GAP_TIMER_ROW, SETTINGS_GAP_LABEL))
        saved_slots = normalize_chat_log_paths(
            self.settings.get("chat_log_paths"),
            self.settings.get("chat_log_path", ""),
        )
        path_vars = []
        latest_vars = []
        remove_btns = []
        latest_state = [{"size": None, "path": None} for _ in range(CHAT_LOG_SLOTS)]

        def update_remove_button(index):
            filled = bool(path_vars[index].get().strip())
            remove_btns[index].configure(state="normal" if filled else "disabled")

        def refresh_latest(index=None):
            indexes = range(CHAT_LOG_SLOTS) if index is None else (index,)
            for i in indexes:
                path = path_vars[i].get().strip()
                state = latest_state[i]
                latest_var = latest_vars[i]
                if path != state["path"]:
                    state["path"] = path
                    state["size"] = None
                if not path:
                    latest_var.set("Latest:")
                    state["size"] = None
                    continue
                if not os.path.isfile(path):
                    latest_var.set("Latest: (file not found)")
                    state["size"] = None
                    continue
                try:
                    size = os.path.getsize(path)
                except OSError:
                    latest_var.set("Latest: (file not found)")
                    continue
                if size == state["size"]:
                    continue
                state["size"] = size
                try:
                    with open(path, "rb") as f:
                        f.seek(max(0, size - CHAT_TAIL_BYTES))
                        tail = f.read().decode("utf-8", errors="replace")
                except OSError:
                    latest_var.set("Latest: (file not found)")
                    continue
                message = ""
                for raw in reversed(tail.splitlines()):
                    line = strip_chat_line(raw)
                    if line:
                        message = line
                        break
                latest_var.set("Latest: " + (message or "(no messages yet)"))

        def browse_start_dir(index):
            candidates = []
            own = path_vars[index].get().strip()
            if own:
                candidates.append(os.path.dirname(own))
            for other, var in enumerate(path_vars):
                if other == index:
                    continue
                path = var.get().strip()
                if path:
                    candidates.append(os.path.dirname(path))
            for folder in candidates:
                if folder and os.path.isdir(folder):
                    return folder
            return os.path.expanduser("~")

        def browse(index):
            chosen = filedialog.askopenfilename(
                parent=win,
                title="Choose Puzzle Pirates chat log",
                initialdir=browse_start_dir(index),
                filetypes=[("Chat logs / text", "*.txt *.log *"), ("All files", "*.*")],
            )
            if not chosen:
                return
            chosen_key = chat_log_key(chosen)
            for other, var in enumerate(path_vars):
                if other != index and chat_log_key(var.get()) == chosen_key:
                    return
            path_vars[index].set(chosen)
            latest_state[index]["size"] = None
            latest_state[index]["path"] = None
            refresh_latest(index)

        def clear_slot(index):
            path_vars[index].set("")
            latest_state[index]["size"] = None
            latest_state[index]["path"] = None
            refresh_latest(index)

        for index in range(CHAT_LOG_SLOTS):
            path_var = tk.StringVar(value=saved_slots[index])
            latest_var = tk.StringVar(value="Latest:")
            path_vars.append(path_var)
            latest_vars.append(latest_var)
            ttk.Entry(tab_timer_logs, textvariable=path_var, takefocus=0).pack(fill="x", pady=(2, 1))
            button_row = ttk.Frame(tab_timer_logs)
            button_row.pack(fill="x", pady=(0, SETTINGS_GAP_TIMER_ROW))
            ttk.Button(button_row, text="Choose chat log", command=lambda i=index: browse(i)).pack(side="left")
            remove_btn = ttk.Button(button_row, text="remove", command=lambda i=index: clear_slot(i), style="Remove.TButton")
            remove_btn.pack(side="left", padx=(SETTINGS_TIMER_BUTTON_GAP, SETTINGS_TIMER_BUTTON_GAP))
            remove_btns.append(remove_btn)
            path_var.trace_add("write", lambda *_args, i=index: update_remove_button(i))
            update_remove_button(index)
            clip = tk.Frame(button_row, height=24, bg=colors["bg"])
            clip.pack(side="left", fill="x", expand=True)
            clip.pack_propagate(False)
            ttk.Label(clip, textvariable=latest_var, anchor="w").place(x=0, y=1, relwidth=1, relheight=1)

        def poll_latest():
            if not win.winfo_exists():
                return
            refresh_latest()
            refresh_folder_count()
            win.after(CHAT_SETTINGS_POLL_MS, poll_latest)

        refresh_latest()
        win.after(CHAT_SETTINGS_POLL_MS, poll_latest)

        ttk.Label(
            tab_timer_logs,
            text=(
                "optional: choose your game folder for a better rumble timer\n"
                "Steam: Program Files (x86)\\Steam\\steamapps\\common\\Puzzle Pirates\n"
                "Normal game client: AppData\\Local\\Puzzle Pirates\\app"
            ),
            justify="left",
        ).pack(anchor="w", pady=(SETTINGS_GAP_ROW + 35, SETTINGS_GAP_LABEL))
        saved_folders = normalize_game_folder_paths(self.settings.get("game_folder_paths"))
        folder_vars = []
        folder_count_vars = []
        folder_remove_btns = []

        def update_folder_remove_button(index):
            filled = bool(folder_vars[index].get().strip())
            folder_remove_btns[index].configure(state="normal" if filled else "disabled")

        def browse_folder_start_dir(index):
            candidates = []
            own = folder_vars[index].get().strip()
            if own:
                candidates.append(own if os.path.isdir(own) else os.path.dirname(own))
            for other, var in enumerate(folder_vars):
                if other == index:
                    continue
                path = var.get().strip()
                if path:
                    candidates.append(path if os.path.isdir(path) else os.path.dirname(path))
            for folder in candidates:
                if folder and os.path.isdir(folder):
                    return folder
            return os.path.expanduser("~")

        def browse_folder(index):
            chosen = filedialog.askdirectory(
                parent=win,
                title="Choose Puzzle Pirates folder",
                initialdir=browse_folder_start_dir(index),
            )
            if not chosen:
                return
            chosen_key = chat_log_key(chosen)
            for other, var in enumerate(folder_vars):
                if other != index and chat_log_key(var.get()) == chosen_key:
                    return
            folder_vars[index].set(chosen)
            refresh_folder_count(index)

        def clear_folder(index):
            folder_vars[index].set("")
            refresh_folder_count(index)

        def refresh_folder_count(index=None):
            indexes = range(GAME_FOLDER_SLOTS) if index is None else (index,)
            for i in indexes:
                folder = folder_vars[i].get().strip()
                count_var = folder_count_vars[i]
                if not folder:
                    count_var.set("")
                    continue
                if not os.path.isdir(folder):
                    count_var.set("folder not found")
                    continue
                count = len(yohoho_log_paths([folder]))
                count_var.set("yohoho log found" if count else "")

        for index in range(GAME_FOLDER_SLOTS):
            folder_var = tk.StringVar(value=saved_folders[index])
            count_var = tk.StringVar(value="")
            folder_vars.append(folder_var)
            folder_count_vars.append(count_var)
            ttk.Entry(tab_timer_logs, textvariable=folder_var, takefocus=0).pack(fill="x", pady=(2, 1))
            folder_button_row = ttk.Frame(tab_timer_logs)
            folder_button_row.pack(fill="x", pady=(0, SETTINGS_GAP_TIMER_ROW))
            ttk.Button(
                folder_button_row,
                text="Choose folder",
                command=lambda i=index: browse_folder(i),
            ).pack(side="left")
            folder_remove_btn = ttk.Button(
                folder_button_row,
                text="remove",
                command=lambda i=index: clear_folder(i),
                style="Remove.TButton",
            )
            folder_remove_btn.pack(side="left", padx=(SETTINGS_TIMER_BUTTON_GAP, SETTINGS_TIMER_BUTTON_GAP))
            folder_remove_btns.append(folder_remove_btn)
            folder_var.trace_add("write", lambda *_args, i=index: update_folder_remove_button(i))
            update_folder_remove_button(index)
            folder_clip = tk.Frame(folder_button_row, height=24, bg=colors["bg"])
            folder_clip.pack(side="left", fill="x", expand=True)
            folder_clip.pack_propagate(False)
            ttk.Label(folder_clip, textvariable=count_var, anchor="w").place(x=0, y=1, relwidth=1, relheight=1)

        refresh_folder_count()

        ttk.Button(  # YOHOHO_LOG_DEBUG — delete this button with the debug section above class App
            tab_timer_logs,
            text="Show yohoho log window",
            command=lambda: open_yohoho_log_debug(self),
        ).pack(anchor="w", pady=(50, 0))

        sheet_toggle = add_toggle_row(
            tab_spreadsheet, "Show sheet tab", YesNoToggle,
            value=self.settings.get("show_sheet_tab", DEFAULT_SETTINGS["show_sheet_tab"]),
        )
        na_toggle = add_toggle_row(
            tab_spreadsheet, "Show NA and - toggle", YesNoToggle,
            value=self.settings.get("show_na_toggle", DEFAULT_SETTINGS["show_na_toggle"]),
        )
        ocean_toggle = add_toggle_row(
            tab_spreadsheet, "Ocean", OceanToggle,
            ocean=self.settings.get("ocean", DEFAULT_SETTINGS["ocean"]),
        )
        sheet_format_toggle = add_toggle_row(
            tab_spreadsheet, "Sheet format", SheetFormatToggle,
            mode=self.settings.get("sheet_format", SHEET_FORMAT_BOTH),
        )
        names_row = ttk.Frame(tab_spreadsheet)
        names_row.pack(fill="x", pady=SETTINGS_GAP_ROW)
        ttk.Label(names_row, text="Auto-convert names").pack(side="left", padx=(0, SETTINGS_LABEL_TO_TOGGLE))
        ttk.Button(names_row, text="open settings", command=self.open_name_convert_settings).pack(side="left")
        ttk.Label(tab_spreadsheet, text="The last 10 runs are saved in the settings file").pack(anchor="w", pady=SETTINGS_GAP_ROW)
        history_toggle = add_toggle_row(
            tab_spreadsheet, "Save run history to a separate file", YesNoToggle,
            value=self.settings.get("save_run_history", DEFAULT_SETTINGS["save_run_history"]),
        )
        history_type_toggle = add_toggle_row(
            tab_spreadsheet, "File type", HistoryFileToggle,
            mode=self.settings.get("history_file_type", DEFAULT_SETTINGS["history_file_type"]),
        )

        def add_volume_row(parent, sound_name, volume):
            row = ttk.Frame(parent)
            row.pack(fill="x", pady=(0, SETTINGS_GAP_ROW))
            ttk.Label(row, text="Volume:").pack(side="left")
            percent = tk.StringVar(value="")
            scale = ttk.Scale(row, from_=0, to=100, orient="horizontal")

            def show(raw):
                percent.set(f"{normalize_sound_volume(round(float(raw)))}%")

            def preview():
                play_sound(sound_name, scale.get(), preview=True)

            speaker = SpeakerButton(row, command=preview, theme=colors)
            speaker.pack(side="right")
            ttk.Label(row, textvariable=percent, width=5, anchor="e").pack(side="right", padx=(0, 6))
            scale.pack(side="left", fill="x", expand=True, padx=(10, 8))
            scale.configure(command=show)
            scale.set(normalize_sound_volume(volume))
            show(scale.get())
            return scale

        dnav_percent_toggle = add_timer_button_row(
            "Show 100% when Dnav is complete",
            self._nav_moon_img,
            widget_cls=DnavDisplayToggle,
            parent=tab_sound,
            mode=normalize_dnav_display(self.settings.get("show_dnav_100", DNAV_DISPLAY_SHOW)),
        )
        dnav_sound_toggle = add_toggle_row(
            tab_sound, "Play a sound when WW Dnav is complete", YesNoToggle,
            gap=(SETTINGS_GAP_ROW, 2),
            value=self.settings.get("sound_dnav_complete", DEFAULT_SETTINGS["sound_dnav_complete"]),
        )
        dnav_volume_scale = add_volume_row(
            tab_sound,
            SOUND_DNAV,
            self.settings.get("sound_dnav_volume", DEFAULT_SETTINGS["sound_dnav_volume"]),
        )
        plank_toggle = add_toggle_row(
            tab_sound, "Visual alert when it is time to plank a CI swabbie", YesNoToggle,
            gap=(10, 2),
            value=self.settings.get("plank_swabbie_reminder", DEFAULT_SETTINGS["plank_swabbie_reminder"]),
        )
        plank_sound_toggle = add_toggle_row(
            tab_sound, "Play a sound when it is time to plank a CI swabbie", YesNoToggle,
            gap=(SETTINGS_GAP_ROW, 2),
            value=self.settings.get("sound_plank_swabbie", DEFAULT_SETTINGS["sound_plank_swabbie"]),
        )
        plank_volume_scale = add_volume_row(
            tab_sound,
            SOUND_PLANK,
            self.settings.get("sound_plank_volume", DEFAULT_SETTINGS["sound_plank_volume"]),
        )

        def apply_settings():
            slots = normalize_chat_log_paths([var.get() for var in path_vars])
            for index, (var, path) in enumerate(zip(path_vars, slots)):
                if var.get().strip() != path:
                    var.set(path)
                    latest_state[index]["size"] = None
                    latest_state[index]["path"] = None
            refresh_latest()
            folders = normalize_game_folder_paths([var.get() for var in folder_vars])
            for var, path in zip(folder_vars, folders):
                if var.get().strip() != path:
                    var.set(path)
            refresh_folder_count()
            self.settings["chat_log_paths"] = list(slots)
            self.settings["chat_log_path"] = first_chat_log_path(slots)
            self.settings["game_folder_paths"] = list(folders)
            self.settings.pop("startup_mode", None)
            self.settings["run_on_startup"] = bool(startup_toggle.value)
            self.settings["forage_count"] = count_toggle.direction
            self.settings["timer_low_seconds"] = normalize_timer_low_seconds(round(float(low_time_scale.get())))
            self.settings["timer_format"] = normalize_timer_format(format_toggle.mode)
            self.settings["text_style"] = normalize_text_style(style_toggle.mode)
            self.settings["text_spacing"] = normalize_text_spacing(spacing_toggle.mode)
            self.settings["names_align"] = normalize_names_align(align_toggle.align)
            self.settings["split_long_text"] = bool(split_toggle.value)
            self.settings["step_split_on_paste"] = bool(step_toggle.value)
            self.settings.pop("player_sort", None)
            self.settings["ask_before_end"] = bool(ask_toggle.value)
            self.settings["auto_new_run"] = bool(auto_toggle.value)
            self.settings["auto_convert_clipboard"] = bool(clipboard_toggle.value)
            self.settings["show_startup_popup"] = bool(welcome_toggle.value)
            self.settings["plank_swabbie_reminder"] = bool(plank_toggle.value)
            if not self.settings["plank_swabbie_reminder"] and self._plank_until:
                self._end_plank_alert(self._plank_gen)
            self.settings["remember_window_size"] = bool(size_toggle.value)
            self.settings["show_sheet_tab"] = bool(sheet_toggle.value)
            self.settings["ocean"] = normalize_ocean(ocean_toggle.ocean)
            self.settings["sheet_format"] = normalize_sheet_format(sheet_format_toggle.mode)
            self.settings["show_na_toggle"] = bool(na_toggle.value)
            self.settings["save_run_history"] = bool(history_toggle.value)
            self.settings["history_file_type"] = normalize_history_file_type(history_type_toggle.mode)
            self.settings["timer_visibility"] = normalize_timer_visibility(timer_toggle.mode)
            self.settings.pop("hide_timer", None)
            self.settings.pop("show_forage_button", None)
            self.settings["show_plank_button"] = bool(plank_button_toggle.value)
            self.settings["show_rumble_button"] = bool(rumble_button_toggle.value)
            self.settings["show_dnav_100"] = normalize_dnav_display(dnav_percent_toggle.mode)
            self.settings.pop("sound_volume", None)
            self.settings["sound_dnav_volume"] = normalize_sound_volume(dnav_volume_scale.get())
            self.settings["sound_dnav_complete"] = bool(dnav_sound_toggle.value)
            self.settings["sound_plank_volume"] = normalize_sound_volume(plank_volume_scale.get())
            self.settings["sound_plank_swabbie"] = bool(plank_sound_toggle.value)
            self.settings.pop("ww_rumble_offset", None)
            self.settings["timer_only_mode"] = bool(timer_only_toggle.value)
            self.settings["column_order"] = normalize_column_order(order_strip.order)
            self.spacing_quick.set_text_style(self.settings["text_style"])
            self.spacing_quick.set_mode(self.settings["text_spacing"])
            self.split_quick.set_value(self.settings["split_long_text"])
            if size_toggle.value:
                self.store_window_size()
            set_run_on_startup(startup_toggle.value)
            save_settings(self.settings)
            self.chat_pos = {}
            self.yohoho_pos = {}
            self.apply_theme()
            self.apply_timer_visibility()
            self.apply_timer_button_visibility()
            self.rebuild_format_checks()
            self._ensure_na_column()
            self.refresh_tabs()
            self.render_current_tab()
            self.apply_timer_only_mode()
            self.sync_paste_hook()
            self.update_timer_text()

        def save():
            apply_settings()
            show_welcome = bool(welcome_toggle.value)
            win.destroy()
            if show_welcome:
                self.root.after(0, self.show_startup_popup)

        button_row = tk.Frame(win, bg=colors["bg"])
        button_row.pack(anchor="w", padx=SETTINGS_PADX, pady=SETTINGS_GAP_SAVE)
        xp_dialog_button(button_row, "save", save).pack(side="left")
        xp_dialog_button(button_row, "cancel", self.close_settings_without_saving).pack(side="left", padx=(NAME_CONVERT_BUTTON_GAP, 0))
        xp_dialog_button(button_row, "apply", apply_settings).pack(side="left", padx=(NAME_CONVERT_BUTTON_GAP, 0))
        ttk.Label(
            win,
            text="Version 1.4.4 Made by Haltime. Contact me for suggestions or bugs :)",
        ).pack(anchor="w", padx=SETTINGS_PADX, pady=(0, SETTINGS_GAP_SAVE))
        self.make_buttons_mouse_only(win, allow_text=False)
        win.geometry(f"{SETTINGS_W}x{SETTINGS_H}")

    def open_name_convert_settings(self):
        existing = self.name_convert_window
        if existing is not None:
            try:
                if existing.winfo_exists():
                    existing.focus_force()
                    return
            except tk.TclError:
                pass
        settings = self.settings_window
        if settings is not None:
            try:
                if settings.winfo_exists():
                    settings.grab_release()
            except tk.TclError:
                pass
        colors = self.theme()
        win = tk.Toplevel(self.root)
        self.name_convert_window = win
        win.title("Auto-convert names")
        win.geometry(f"{NAME_CONVERT_W}x{NAME_CONVERT_H}")
        win.minsize(NAME_CONVERT_MIN_W, NAME_CONVERT_MIN_H)
        win.resizable(NAME_CONVERT_RESIZABLE, NAME_CONVERT_RESIZABLE)
        self.apply_theme(win)

        def clear_ref(_event=None):
            if self.name_convert_window is win:
                self.name_convert_window = None

        win.bind("<Destroy>", clear_ref)

        sheet_var = tk.BooleanVar(value=self.settings.get("convert_on_sheet_tab", True))
        normal_var = tk.BooleanVar(value=self.settings.get("convert_on_normal_tabs", False))
        check_opts = {
            "bg": colors["bg"],
            "fg": colors["fg"],
            "activebackground": colors["bg"],
            "activeforeground": colors["fg"],
            "selectcolor": colors["entry_bg"],
            "highlightthickness": 0,
            "font": ("Segoe UI", 10),
            "anchor": "w",
        }
        tk.Checkbutton(win, text="Convert on sheet tab", variable=sheet_var, **check_opts).pack(anchor="w", padx=NAME_CONVERT_PAD_X, pady=(NAME_CONVERT_CHECK_TOP, 0))
        tk.Checkbutton(win, text="Convert on normal tabs", variable=normal_var, **check_opts).pack(anchor="w", padx=NAME_CONVERT_PAD_X, pady=(NAME_CONVERT_CHECK_GAP, NAME_CONVERT_CHECK_BOTTOM))

        table = tk.Frame(win, bg=colors["border"], bd=1)
        table.pack(fill="both", expand=True, padx=NAME_CONVERT_PAD_X, pady=(0, NAME_CONVERT_TABLE_BOTTOM))
        header = tk.Frame(table, bg=colors["tab_bg"])
        header.pack(fill="x")
        tk.Label(header, text="convert this", bg=colors["tab_bg"], fg=colors["fg"], font=NAME_CONVERT_HEADER_FONT, anchor="w").pack(side="left", fill="x", expand=True, padx=(NAME_CONVERT_HEADER_LEFT, NAME_CONVERT_CELL_GAP))
        tk.Label(header, text="", bg=colors["tab_bg"], width=2).pack(side="left")
        tk.Label(header, text="to this", bg=colors["tab_bg"], fg=colors["fg"], font=NAME_CONVERT_HEADER_FONT, anchor="w").pack(side="left", fill="x", expand=True, padx=(NAME_CONVERT_CELL_GAP, NAME_CONVERT_HEADER_RIGHT))

        body = tk.Frame(table, bg=colors["bg"])
        body.pack(fill="both", expand=True)
        canvas = tk.Canvas(body, bg=colors["entry_bg"], highlightthickness=0, height=NAME_CONVERT_LIST_H, yscrollincrement=1)
        vbar = tk.Scrollbar(body, orient="vertical", command=canvas.yview)
        canvas.configure(yscrollcommand=vbar.set)
        vbar.pack(side="right", fill="y")
        canvas.pack(side="left", fill="both", expand=True)
        rows_frame = tk.Frame(canvas, bg=colors["entry_bg"])
        rows_window = canvas.create_window((NAME_CONVERT_BOX_PAD, NAME_CONVERT_BOX_PAD), window=rows_frame, anchor="nw")

        alt_vars = []
        main_vars = []
        row_frames = []
        fitting = {"on": False}

        def fit_scroll(_event=None):
            canvas.update_idletasks()
            width = max(canvas.winfo_width() - (NAME_CONVERT_BOX_PAD * 2), 1)
            canvas.itemconfigure(rows_window, width=width)
            box = canvas.bbox(rows_window)
            if not box:
                return
            canvas.configure(scrollregion=(0, 0, box[2] + NAME_CONVERT_BOX_PAD, box[3] + NAME_CONVERT_BOX_PAD))
            first, _last = canvas.yview()
            if first < 0:
                canvas.yview_moveto(0)

        def last_used_index():
            last = -1
            for i, (alt_var, main_var) in enumerate(zip(alt_vars, main_vars)):
                if alt_var.get().strip() or main_var.get().strip():
                    last = i
            return last

        def add_row(alt, main):
            alt_var = tk.StringVar(value=alt)
            main_var = tk.StringVar(value=main)
            alt_vars.append(alt_var)
            main_vars.append(main_var)
            row = tk.Frame(rows_frame, bg=colors["entry_bg"])
            row.pack(fill="x", pady=NAME_CONVERT_ROW_GAP)
            row_frames.append(row)
            entry_opts = {
                "relief": "solid",
                "bd": 1,
                "bg": NAME_CONVERT_CELL_BG,
                "fg": NAME_CONVERT_CELL_FG,
                "insertbackground": NAME_CONVERT_CELL_FG,
                "highlightthickness": 1,
                "highlightbackground": NAME_CONVERT_CELL_BORDER,
                "highlightcolor": NAME_CONVERT_CELL_FOCUS,
                "font": NAME_CONVERT_CELL_FONT,
            }
            alt_entry = tk.Entry(row, textvariable=alt_var, **entry_opts)
            main_entry = tk.Entry(row, textvariable=main_var, **entry_opts)
            alt_entry.pack(side="left", fill="x", expand=True, ipady=NAME_CONVERT_CELL_PAD_Y, padx=(0, NAME_CONVERT_CELL_GAP))
            tk.Label(row, text=NAME_CONVERT_ARROW, bg=colors["entry_bg"], fg=colors["fg"], width=2).pack(side="left")
            main_entry.pack(side="left", fill="x", expand=True, ipady=NAME_CONVERT_CELL_PAD_Y, padx=(NAME_CONVERT_CELL_GAP, 0))

            def case_main(_event=None, var=main_var):
                cased = proper_name_case(var.get().strip())
                if var.get() != cased:
                    var.set(cased)

            alt_entry.bind("<FocusOut>", lambda _e: win.after_idle(fit_rows))
            alt_entry.bind("<Return>", lambda _e: win.after_idle(fit_rows))
            main_entry.bind("<FocusOut>", lambda _e: (case_main(), win.after_idle(fit_rows)))
            main_entry.bind("<Return>", lambda _e: (case_main(), win.after_idle(fit_rows)))

        def fit_rows(_event=None):
            if fitting["on"] or not win.winfo_exists():
                return
            fitting["on"] = True
            try:
                needed = last_used_index() + 1 + NAME_CONVERT_EMPTY_BELOW
                while len(alt_vars) < needed:
                    add_row("", "")
                focused = win.focus_get()
                while len(alt_vars) > needed:
                    row = row_frames[-1]
                    if focused is not None and str(focused).startswith(str(row)):
                        break
                    alt_vars.pop()
                    main_vars.pop()
                    row_frames.pop().destroy()
                fit_scroll()
            finally:
                fitting["on"] = False

        for alt, main in self.settings.get("name_conversions") or []:
            add_row(alt, main)
        for _ in range(NAME_CONVERT_EMPTY_BELOW):
            add_row("", "")
        rows_frame.bind("<Configure>", fit_scroll)
        canvas.bind("<Configure>", fit_scroll)

        def on_mousewheel(event):
            canvas.yview_scroll(int(-1 * (event.delta / 120)), "units")
            first, _last = canvas.yview()
            if first < 0:
                canvas.yview_moveto(0)

        canvas.bind("<Enter>", lambda _e: canvas.bind_all("<MouseWheel>", on_mousewheel))
        canvas.bind("<Leave>", lambda _e: canvas.unbind_all("<MouseWheel>"))

        buttons = tk.Frame(win, bg=colors["bg"])
        buttons.pack(fill="x", padx=NAME_CONVERT_PAD_X, pady=(0, NAME_CONVERT_BUTTON_BOTTOM))

        def apply_names():
            pairs = []
            for alt_var, main_var in zip(alt_vars, main_vars):
                alt = alt_var.get().strip()
                main = proper_name_case(main_var.get().strip())
                if main_var.get() != main:
                    main_var.set(main)
                if alt or main:
                    pairs.append([alt, main])
            self.settings["convert_on_sheet_tab"] = bool(sheet_var.get())
            self.settings["convert_on_normal_tabs"] = bool(normal_var.get())
            self.settings["name_conversions"] = pairs
            save_settings(self.settings)
            self.render_current_tab()

        def save():
            apply_names()
            win.destroy()

        def cancel():
            win.destroy()

        xp_dialog_button(buttons, "save", save).pack(side="left")
        xp_dialog_button(buttons, "cancel", cancel).pack(side="left", padx=(NAME_CONVERT_BUTTON_GAP, 0))
        xp_dialog_button(buttons, "apply", apply_names).pack(side="left", padx=(NAME_CONVERT_BUTTON_GAP, 0))
        win.protocol("WM_DELETE_WINDOW", cancel)
        self.make_buttons_mouse_only(win)

    def start_watch(self):
        self.watching = True
        if self.watch_thread and self.watch_thread.is_alive():
            return
        self.last_seen = None
        prime_clipboard()
        self.watch_thread = threading.Thread(target=self.watch_loop, daemon=True)
        self.watch_thread.start()

    def stop_watch(self):
        self.watching = False

    def clipboard_text_for(self, data, prior):
        options = self.format_options()
        if self.settings.get("convert_on_normal_tabs"):
            pairs = self.settings.get("name_conversions") or []
            if is_duty_entry(data) and prior:
                series = converted_entries(list(prior) + [data], pairs)
                return format_entries(series, options, through_index=len(series) - 1, avg_tab=False)
            return format_entries(converted_entries([data], pairs), options, through_index=0, avg_tab=False)
        if is_duty_entry(data) and prior:
            series = list(prior) + [data]
            return format_entries(series, options, through_index=len(series) - 1, avg_tab=False)
        return format_entries([data], options, through_index=0, avg_tab=False)

    def watch_loop(self):
        while True:
            if self.watching:
                try:
                    current = clipboard_paste()
                except Exception:
                    time.sleep(POLL_SECONDS)
                    continue
                if current != self._border_seen:
                    self._border_seen = current
                    self.root.after(0, self.refresh_copy_border, current)
                    self.root.after(0, self.sync_paste_hook)
                if current != self.last_seen and current != self.set_by_us:
                    self.last_seen = current
                    data = parse_clipboard_json(current)
                    blocked = data is not None and self.is_blocked_duplicate(data)
                    prior = self.entries if self.session_state == "running" else []
                    if blocked and data is not None and is_duty_entry(data) and prior and same_report(prior[-1], data):
                        prior = prior[:-1]
                    data, new_text = try_convert(current, self.format_options(), prior)
                    if data is not None:
                        converted_text = self.clipboard_text_for(data, prior)
                        if converted_text:
                            new_text = converted_text
                    split_on = bool(self.settings.get("split_long_text", True))
                    fray_number = len(prior) + 1 if data is not None and is_duty_entry(data) else None
                    if new_text:
                        clip_text = clipboard_split_text(new_text, split_on, fray_number)
                        new_text = split_long_text(new_text, split_on, fray_number)
                    else:
                        clip_text = new_text
                    if new_text and new_text != current:
                        if data is not None and not blocked:
                            self.mark_accepted(data)
                        if self.settings.get("auto_convert_clipboard", True):
                            for _ in range(3):
                                try:
                                    clipboard_copy(clip_text)
                                    self.set_by_us = clip_text
                                    self.last_seen = clip_text
                                    break
                                except Exception:
                                    time.sleep(0.05)
                        if not blocked:
                            self.root.after(0, self.on_converted, data, new_text)
                        else:
                            self.root.after(0, self.on_converted_blocked, data, new_text)
            time.sleep(POLL_SECONDS)

    def on_converted_blocked(self, data, text):
        self.last_data = data
        self.selected_tab = "latest"
        self.preview_tab = None
        self.update_tab_styles()
        self.render_current_tab()

    def on_converted(self, data, text):
        if self.session_state == "waiting" and data is not None and is_duty_entry(data):
            self.start_new_session()
        self.last_data = data
        if isinstance(data, dict) and data.get("_ww_baron_haul"):
            self._consume_baron_haul_seconds()
        if self.session_state == "running" and data is not None and is_duty_entry(data):
            if "_na" not in data:
                data["_na"] = {}
            self.entries.append(data)
            self.selected_tab = "latest"
            self.preview_tab = None
            self.refresh_tabs()
            self._maybe_plank_swabbie(force=self._plank_button_forces_alert())
        else:
            self.selected_tab = "latest"
            self.preview_tab = None
            self.update_tab_styles()
        self.render_current_tab()

    def start_chat_watch(self):
        if self.chat_thread and self.chat_thread.is_alive():
            return
        self.chat_watching = True
        self.chat_thread = threading.Thread(target=self.chat_loop, daemon=True)
        self.chat_thread.start()

    def chat_loop(self):
        while self.chat_watching:
            folders = normalize_game_folder_paths(self.settings.get("game_folder_paths"))
            yohoho_paths = yohoho_log_paths(folders)
            slots = normalize_chat_log_paths(
                self.settings.get("chat_log_paths"),
                self.settings.get("chat_log_path", ""),
            )
            active = set()
            for path in slots:
                if not path or not os.path.isfile(path):
                    continue
                key = chat_log_key(path)
                active.add(key)
                try:
                    size = os.path.getsize(path)
                    pos = self.chat_pos.get(key)
                    if pos is None or size < pos:
                        self.chat_pos[key] = size
                    elif size > pos:
                        with open(path, "r", encoding="utf-8", errors="replace") as f:
                            f.seek(pos)
                            chunk = f.read()
                            self.chat_pos[key] = f.tell()
                        if chunk:
                            self.root.after(0, self.handle_chat_chunk, chunk)
                except Exception:
                    pass
            for key in list(self.chat_pos):
                if key not in active:
                    self.chat_pos.pop(key, None)
            yohoho_active = set()
            for path in yohoho_paths:
                key = chat_log_key(path)
                yohoho_active.add(key)
                try:
                    size = os.path.getsize(path)
                    pos = self.yohoho_pos.get(key)
                    if pos is None or size < pos:
                        self.yohoho_pos[key] = size
                    elif size > pos:
                        with open(path, "r", encoding="utf-8", errors="replace") as f:
                            f.seek(pos)
                            chunk = f.read()
                            self.yohoho_pos[key] = f.tell()
                        if chunk:
                            self.root.after(0, self.handle_yohoho_chunk, chunk)
                except Exception:
                    pass
            for key in list(self.yohoho_pos):
                if key not in yohoho_active:
                    self.yohoho_pos.pop(key, None)
            time.sleep(CHAT_POLL_SECONDS)

    def handle_chat_chunk(self, chunk):
        saw_ci = saw_lair = False
        last_mode = None
        for raw in chunk.splitlines():
            line = strip_chat_line(raw)
            if not line:
                continue
            low = line.lower()
            key = chat_exact_key(line)
            gather = GATHER_TIMER_RE.match(key)
            if gather is not None:
                self.start_gather_countdown(int(gather.group(1)))
            left = parse_chart_left(key)
            if left is not None:
                self.set_chart_percent(left)
            if CHART_ALL_PHRASE in key:
                self.set_chart_percent("100%")
            if key.startswith(FLEE_TIMER_PREFIX):
                self.chart_percent = None
                self.stop_timer()
            if any(key.startswith(prefix) for prefix in WW_DETECT_PREFIX):
                last_mode = "ww"
                self.apply_detected_mode("ww")
            stations = parse_ww_stations(key)
            if stations is not None:
                self.ww_standing, self.ww_standing_total = stations
                if self.settings.get("timer_mode") == "ww":
                    self.start_ww_forage_countdown()
            if key.startswith(WW_RUMBLE_TRIGGER_PREFIX):
                self.start_timer("ww_rumble")
            if low.startswith(TIMER_120_TRIGGER_PREFIX):
                self.stop_visible_rumble()
                if self.settings.get("timer_mode") != "ww":
                    self.start_timer("forage")
            elif low.startswith(CI_RUMBLE_TRIGGER_PREFIX):
                saw_ci = True
                last_mode = "ci"
                now = time.time()
                if now - self.last_rumble_trigger_at >= CI_RUMBLE_TRIGGER_IGNORE_SECONDS:
                    self.last_rumble_trigger_at = now
                    self.start_timer("rumble")
            if low.startswith(YARR_STANDARD_PREFIX):
                self.start_timer("standard")
            if normalize_timer_mode(self.settings.get("timer_mode")) == "ww":
                if key == BARON_HAUL_START:
                    self.start_baron_haul_timer()
                elif key == BARON_HAUL_STOP:
                    self.stop_baron_haul_timer()
            if low.startswith(PETE_PAUSE_PREFIX):
                self.pause_timer()
            elif low.startswith(PETE_RESUME_PREFIX):
                self.resume_timer()
            if low.startswith(CI_DETECT_PREFIX):
                saw_ci = True
                last_mode = "ci"
            elif low.startswith(LAIR_DETECT_PREFIX):
                saw_lair = True
                last_mode = "lair"
        if last_mode == "ww":
            return
        if saw_lair:
            self.apply_detected_mode("lair")
        elif saw_ci:
            self.apply_detected_mode("ci")

    def handle_yohoho_chunk(self, chunk):
        note_yohoho_log_debug(self, chunk)  # YOHOHO_LOG_DEBUG — delete this line with the debug section above class App
        if not chunk:
            return
        for raw in chunk.splitlines():
            if yohoho_rumble_ready(raw) and not self._rumble_timer_going():
                self.start_timer("rumble", elapsed=-CI_RUMBLE_START_SECONDS)

    def _rumble_timer_going(self):
        return self.timer_running and self.timer_kind in ("rumble", "ww_rumble")

    def _rumble_display_value(self):
        if not self.timer_running or self.timer_kind not in ("rumble", "ww_rumble"):
            return None
        if self.timer_kind == "ww_rumble":
            return ww_rumble_shown_seconds(self._timer_elapsed_seconds())
        return int(self._timer_elapsed_seconds()) + CI_RUMBLE_START_SECONDS

    def _current_run_has_numbered_tabs(self):
        # After end run, leftover tabs stay up until the next run starts.
        # Those belong to the previous run and must not lengthen this forage.
        return self.session_state == "running" and bool(self.entries)

    def _adopt_open_na_tab(self):
        if not self._current_run_has_numbered_tabs():
            return
        last = self.entries[-1]
        if not isinstance(last, dict) or not last.get("_na_tab") or last.get("_ww_time_na"):
            return
        if last.get("_ww_forage_gen") is None:
            last["_ww_forage_gen"] = self._ww_forage_gen

    def _sync_latest_na_score(self, allotted):
        if not self.entries:
            return False
        last = self.entries[-1]
        gen = getattr(self, "_ww_forage_gen", None)
        if not isinstance(last, dict) or not last.get("_na_tab") or last.get("_ww_time_na"):
            return False
        if gen is None or last.get("_ww_forage_gen") != gen:
            return False
        was_unknown = bool(last.get("_ww_time_unknown") or last.get("_ww_was_unknown"))
        last["_ww_full_seconds"] = allotted
        last.pop("_ww_time_unknown", None)
        last.pop("_ww_was_unknown", None)
        shown = float(TIMER_MAX_SECONDS) if last.get("_ww_flat_tab1") else allotted
        if last.get("_ww_seconds") == shown and not was_unknown:
            return False
        last["_ww_seconds"] = shown
        return True

    def _ww_report_allotted_seconds(self):
        if self._current_run_has_numbered_tabs():
            return ww_allotted_seconds(self.ww_standing, self.ww_standing_total)
        return float(TIMER_MAX_SECONDS)

    def _ww_display_allotted_seconds(self):
        # Timer only mode shows the real total. The duty report still keeps the forced 2 minutes.
        if self.settings.get("timer_only_mode"):
            return ww_allotted_seconds(self.ww_standing, self.ww_standing_total)
        return self._ww_report_allotted_seconds()

    def _set_ww_forage_clock(self):
        if self._current_run_has_numbered_tabs():
            allotted = ww_allotted_seconds(self.ww_standing, self.ww_standing_total)
            changed = self._sync_latest_na_score(allotted)
        else:
            allotted = float(TIMER_MAX_SECONDS)
            changed = False
        self.ww_report_seconds = allotted
        self.ww_forage_start = self._ww_display_allotted_seconds() + WW_FORAGE_DISPLAY_EXTRA
        return changed

    def _refresh_running_ww_forage(self):
        if self.timer_running and self.timer_kind == "ww_forage":
            self._set_ww_forage_clock()
            self.update_timer_text()

    def start_ww_forage_countdown(self):
        self._ww_forage_gen = getattr(self, "_ww_forage_gen", 0) + 1
        self._adopt_open_na_tab()
        if self._set_ww_forage_clock():
            self.render_current_tab()
        self.start_timer("ww_forage")

    def start_gather_countdown(self, seconds):
        self.gather_start = max(0, int(seconds))
        mode = normalize_dnav_display(self.settings.get("show_dnav_100", DNAV_DISPLAY_SHOW))
        keep_moons = bool(self.chart_percent) and mode in (DNAV_DISPLAY_SHOW, DNAV_DISPLAY_GREEN)
        self.start_timer("gather", keep_chart=keep_moons)

    def stop_visible_rumble(self):
        if self.timer_running and self.timer_kind in ("rumble", "ww_rumble", "standard"):
            self.stop_timer()

    def _clear_standard_hold(self):
        self.standard_hold_value = None
        self.standard_hold_until = 0

    def _standard_hold_showing(self):
        if self.standard_hold_value is None or not self.standard_hold_until:
            return False
        if time.time() >= self.standard_hold_until:
            self._clear_standard_hold()
            return False
        return True

    def _baron_haul_seconds_for_report(self):
        if self.baron_haul_active and self.timer_running and self.timer_kind == "standard":
            return max(0.0, float(self._timer_elapsed_seconds()))
        if self.baron_haul_pending and self.baron_haul_seconds is not None:
            return max(0.0, float(self.baron_haul_seconds))
        return None

    def _consume_baron_haul_seconds(self):
        self.baron_haul_pending = False

    def start_baron_haul_timer(self):
        self.baron_haul_seconds = None
        self.baron_haul_pending = False
        self._clear_standard_hold()
        self.start_timer("standard")
        self.baron_haul_active = True

    def stop_baron_haul_timer(self):
        if not self.baron_haul_active:
            return
        seconds = 0.0
        if self.timer_running and self.timer_kind == "standard":
            seconds = max(0.0, float(self._timer_elapsed_seconds()))
        self.baron_haul_active = False
        self.baron_haul_seconds = seconds
        self.baron_haul_pending = True
        self.standard_hold_value = seconds
        self.standard_hold_until = time.time() + STANDARD_HOLD_SECONDS
        self.stop_timer()

    def start_timer(self, kind, elapsed=0.0, keep_chart=False):
        if not keep_chart:
            self.chart_percent = None
        self._clear_standard_hold()
        self.baron_haul_active = False
        self.timer_paused = False
        self.timer_paused_elapsed = 0.0
        self.timer_pause_hover = False
        self.timer_kind = kind
        self.timer_running = True
        self.timer_started_at = time.time() - elapsed
        self._sync_pause_overlay()
        self.update_timer_text()

    def stop_timer(self):
        self.timer_running = False
        self.timer_started_at = None
        self.timer_kind = None
        self.timer_paused = False
        self.timer_paused_elapsed = 0.0
        self.timer_pause_hover = False
        self._sync_pause_overlay()
        self.update_timer_text()

    def _timer_elapsed_seconds(self):
        if self.timer_paused:
            return self.timer_paused_elapsed
        if self.timer_started_at is None:
            return 0.0
        return time.time() - self.timer_started_at

    def pause_timer(self):
        if self.timer_paused or not self.timer_running or self.timer_started_at is None:
            return
        self.timer_paused_elapsed = time.time() - self.timer_started_at
        self.timer_paused = True
        self.timer_pause_hover = self._pointer_over_timer_box()
        self._sync_pause_overlay()
        self.update_timer_text()

    def resume_timer(self):
        if not self.timer_paused:
            return
        self.timer_started_at = time.time() - self.timer_paused_elapsed
        self.timer_paused = False
        self.timer_paused_elapsed = 0.0
        self.timer_pause_hover = False
        self._sync_pause_overlay()
        self.update_timer_text()

    def _pointer_over_timer_box(self):
        try:
            if not self.timer_canvas.winfo_ismapped():
                return False
            px, py = self.root.winfo_pointerxy()
            x = self.timer_canvas.winfo_rootx()
            y = self.timer_canvas.winfo_rooty()
            width = self.timer_canvas.winfo_width()
            height = self.timer_canvas.winfo_height()
            if not (x <= px < x + width and y <= py < y + height):
                return False
            bx = self.mode_toggle.winfo_rootx()
            by = self.mode_toggle.winfo_rooty()
            bw = self.mode_toggle.winfo_width()
            bh = self.mode_toggle.winfo_height()
            if bx <= px < bx + bw and by <= py < by + bh:
                return False
            gear = getattr(self, "gear_button", None)
            if gear is not None and self._timer_only_layout:
                try:
                    if gear.winfo_ismapped():
                        gx, gy = gear.winfo_rootx(), gear.winfo_rooty()
                        gw, gh = gear.winfo_width(), gear.winfo_height()
                        if gx <= px < gx + gw and gy <= py < gy + gh:
                            return False
                except tk.TclError:
                    pass
            if self._rumble_button_hit(px - x, py - y) or self._plank_button_hit(px - x, py - y):
                return False
            return True
        except tk.TclError:
            return False

    def _event_on_mode_toggle(self, event):
        try:
            return 0 <= event.x < self.mode_toggle.winfo_width() and 0 <= event.y < self.mode_toggle.winfo_height()
        except tk.TclError:
            return False

    def _image_button_hit(self, img, left, top, x, y):
        if img is None:
            return False
        ix = int(x) - left
        iy = int(y) - top
        if not (0 <= ix < img.width() and 0 <= iy < img.height()):
            return False
        try:
            return not img.transparency_get(ix, iy)
        except tk.TclError:
            return False

    def _timer_button_shown(self, item_id):
        try:
            return self.timer_canvas.itemcget(item_id, "state") != "hidden"
        except tk.TclError:
            return False

    def _raise_timer_side_buttons(self):
        for item in (
            getattr(self, "plank_button_id", None),
            getattr(self, "plank_border_id", None),
            getattr(self, "rumble_button_id", None),
        ):
            if item is None:
                continue
            try:
                self.timer_canvas.tag_raise(item)
            except tk.TclError:
                pass

    def _plank_button_visible(self):
        return bool(self.settings.get("show_plank_button", False)) and normalize_timer_mode(self.settings.get("timer_mode")) == "ci"

    def _plank_button_forces_alert(self):
        return bool(self._plank_button_armed and self._plank_button_visible())

    def _forage_slot_top(self):
        return TIMER_BUTTON_TOP + CompactModeToggle.HEIGHT + CI_FORAGE_GAP

    def _forage_120_center(self):
        return (
            TIMER_BUTTON_LEFT + FORAGE_120_W // 2,
            self._forage_slot_top() + FORAGE_120_H // 2,
        )

    def _plank_button_origin(self):
        cx, cy = self._forage_120_center()
        img = self._plank_img
        return cx - img.width() // 2, cy - img.height() // 2

    def apply_timer_button_visibility(self):
        plank = "normal" if self._plank_button_visible() else "hidden"
        rumble = "normal" if self.settings.get("show_rumble_button", False) else "hidden"
        self.timer_canvas.itemconfigure(self.plank_button_id, state=plank)
        self.timer_canvas.itemconfigure(self.rumble_button_id, state=rumble)
        self._sync_plank_button_border()
        tip = self._timer_button_tip_text
        if tip == "Show plank-swabbie alert after next forage" and plank == "hidden":
            self._hide_timer_button_tip()
        elif tip == "start rumble timer" and rumble == "hidden":
            self._hide_timer_button_tip()

    def _sync_plank_button_border(self):
        shown = self._plank_button_visible() and self._plank_button_armed
        try:
            self.timer_canvas.itemconfigure(self.plank_border_id, state="normal" if shown else "hidden")
            if shown:
                self.timer_canvas.tag_raise(self.plank_button_id)
                self.timer_canvas.tag_raise(self.plank_border_id)
        except tk.TclError:
            pass

    def _rumble_button_top(self):
        return self._forage_slot_top() + FORAGE_120_H + FORAGE_RUMBLE_GAP

    def _rumble_button_hit(self, x, y):
        img = getattr(self, "_rumble_img", None)
        if img is None or not self._timer_button_shown(self.rumble_button_id):
            return False
        return self._image_button_hit(img, TIMER_BUTTON_LEFT, self._rumble_button_top(), x, y)

    def _plank_button_hit(self, x, y):
        img = getattr(self, "_plank_img", None)
        if img is None or not self._timer_button_shown(self.plank_button_id):
            return False
        left, top = self._plank_button_origin()
        if self._image_button_hit(img, left, top, x, y):
            return True
        border = getattr(self, "_plank_border_img", None)
        if border is None or not self._plank_button_armed or not self._timer_button_shown(self.plank_border_id):
            return False
        return self._image_button_hit(border, left - PLANK_BUTTON_BORDER, top - PLANK_BUTTON_BORDER, x, y)

    def on_plank_button(self):
        if not self._plank_button_visible():
            return
        self._plank_button_armed = not self._plank_button_armed
        self._sync_plank_button_border()

    def _press_timer_button(self, kind, start):
        now = time.time()
        running_same = bool(self.timer_running and self.timer_kind == kind)
        armed_kind = getattr(self, "_button_cancel_kind", None)
        armed_at = getattr(self, "_button_cancel_at", 0)
        if running_same and armed_kind == kind and now - armed_at < TIMER_BUTTON_CANCEL_SECONDS:
            self._button_cancel_kind = None
            self._button_cancel_at = 0
            self.stop_timer()
            return
        if running_same:
            self._button_cancel_kind = kind
            self._button_cancel_at = now
        else:
            self._button_cancel_kind = None
            self._button_cancel_at = 0
        start()

    def on_rumble_button(self):
        self._press_timer_button(
            "rumble",
            lambda: self.start_timer("rumble", elapsed=-CI_RUMBLE_START_SECONDS),
        )

    def on_timer_box_click(self, event):
        if self._plank_button_hit(event.x, event.y):
            self.on_plank_button()
            return
        if self._rumble_button_hit(event.x, event.y):
            self.on_rumble_button()
            return
        if not self.timer_paused or self._event_on_mode_toggle(event):
            return
        self.resume_timer()

    def on_timer_box_motion(self, event):
        self._sync_timer_button_tip(event)
        if self.timer_paused:
            return
        cursor = "hand2" if self._plank_button_hit(event.x, event.y) or self._rumble_button_hit(event.x, event.y) else ""
        if str(self.timer_canvas.cget("cursor")) != cursor:
            self.timer_canvas.configure(cursor=cursor)

    def _hide_timer_button_tip(self):
        tip = getattr(self, "_timer_button_tip", None)
        if tip is not None:
            try:
                tip.destroy()
            except tk.TclError:
                pass
        self._timer_button_tip = None
        self._timer_button_tip_text = None

    def _show_timer_button_tip(self, text, left, top):
        self._hide_timer_button_tip()
        tip = tk.Toplevel(self.root)
        tip.wm_overrideredirect(True)
        tip.wm_attributes("-topmost", True)
        label = tk.Label(
            tip,
            text=text,
            bg="#222222",
            fg="#FFFFFF",
            relief="solid",
            borderwidth=1,
            padx=WARNING_TOOLTIP_PADX,
            pady=WARNING_TOOLTIP_PADY,
            font=("Segoe UI", 9),
            wraplength=WARNING_TOOLTIP_WRAP,
            justify="left",
        )
        label.pack()
        tip.update_idletasks()
        x = self.timer_canvas.winfo_rootx() + int(left) + 16
        y = self.timer_canvas.winfo_rooty() + int(top) + 24
        tip.wm_geometry(f"+{x}+{y}")
        self._timer_button_tip = tip
        self._timer_button_tip_text = text

    def _sync_timer_button_tip(self, event):
        if self._plank_button_hit(event.x, event.y):
            text = "Show plank-swabbie alert after next forage"
            left, top = self._plank_button_origin()
        elif self._rumble_button_hit(event.x, event.y):
            text = "start rumble timer"
            left, top = TIMER_BUTTON_LEFT, self._rumble_button_top()
        else:
            self._hide_timer_button_tip()
            return
        if self._timer_button_tip_text == text and self._timer_button_tip is not None:
            return
        self._show_timer_button_tip(text, left, top)

    def on_timer_box_enter(self, _event=None):
        self.pointer_over_window = True
        self._update_pause_hover()
        self._sync_timer_gear()

    def on_timer_box_leave(self, _event=None):
        self._hide_timer_button_tip()
        if not self.timer_paused:
            self.timer_canvas.configure(cursor="")
        if self.timer_pause_hover:
            self.timer_pause_hover = False
            self._sync_pause_overlay()
        self.root.after(10, self._update_pause_hover)
        self.root.after(20, self._refresh_pointer_timer)

    def on_mode_toggle_enter(self, _event=None):
        self._hide_timer_button_tip()
        if self.timer_pause_hover:
            self.timer_pause_hover = False
            self._sync_pause_overlay()

    def _update_pause_hover(self):
        if not self.timer_paused:
            return
        hover = self._pointer_over_timer_box()
        if hover == self.timer_pause_hover:
            return
        self.timer_pause_hover = hover
        self._sync_pause_overlay()

    def _sync_pause_overlay(self):
        if self.pause_overlay_id is None:
            return
        if not self.timer_paused:
            self.timer_canvas.itemconfigure(self.pause_overlay_id, state="hidden")
            self.timer_canvas.configure(cursor="")
            self.mode_toggle.set_dimmed(False)
            return
        image = self._play_img if self.timer_pause_hover else self._pause_img
        self.timer_canvas.itemconfigure(self.pause_overlay_id, image=image, state="normal")
        self.timer_canvas.tag_raise(self.pause_overlay_id)
        self._raise_timer_side_buttons()
        if self.mode_window_id is not None:
            self.timer_canvas.tag_raise(self.mode_window_id)
        if getattr(self, "gear_window_id", None) is not None and self._timer_only_layout:
            self.timer_canvas.tag_raise(self.gear_window_id)
        self.timer_canvas.configure(cursor="hand2")
        self.mode_toggle.set_dimmed(True)
        self._raise_plank_text()

    def _chat_log_selected(self):
        slots = normalize_chat_log_paths(
            self.settings.get("chat_log_paths"),
            self.settings.get("chat_log_path", ""),
        )
        return any(path and os.path.isfile(path) for path in slots)

    def _show_no_chat_log_text(self):
        if self._plank_until:
            return
        self._hide_rumble_clock()
        self.timer_canvas.itemconfigure(self.timer_ph_id, text="")
        self.timer_canvas.itemconfigure(
            self.timer_num_id,
            text="no chat log\nselected",
            font=("Segoe UI", 14, "bold"),
            state="normal",
        )
        self.timer_canvas.coords(self.timer_num_id, TIMER_CENTER_X, TIMER_CENTER_Y)
        self._sync_ww_total_label(False)
        self._hide_chart_percent()

    def _show_stopped_timer(self):
        if self._plank_until:
            return
        if not self._chat_log_selected():
            self._show_no_chat_log_text()
            return
        self.set_timer_display(self._format_forage_number(0), "")

    def _format_forage_number(self, value):
        return format_forage_seconds(value, self.settings.get("timer_format"))

    def update_timer_text(self):
        try:
            if not self.timer_running or self.timer_started_at is None:
                if self._standard_hold_showing():
                    self.set_timer_display(
                        format_rumble_clock(int(self.standard_hold_value)),
                        "",
                        rumble=True,
                    )
                    return
                self._show_stopped_timer()
                return
            elapsed_exact = self._timer_elapsed_seconds()
            elapsed = int(elapsed_exact)
            if self.timer_kind == "forage":
                offset = self.forage_offset_seconds()
                if self.settings.get("forage_count") == "down":
                    value = TIMER_MAX_SECONDS + offset - elapsed
                    if value > 0:
                        self.set_timer_display(self._format_forage_number(value), "")
                    elif value >= -TIMER_HOLD_AT_MAX_SECONDS:
                        self.chart_percent = None
                        self.set_timer_display(self._format_forage_number(0), "")
                    else:
                        self.chart_percent = None
                        self.timer_running = False
                        self.timer_started_at = None
                        self.timer_kind = None
                        self._show_stopped_timer()
                    return
                value = elapsed - offset
                if value <= TIMER_MAX_SECONDS:
                    self.set_timer_display(self._format_forage_number(value), "")
                elif value <= TIMER_MAX_SECONDS + TIMER_HOLD_AT_MAX_SECONDS:
                    self.set_timer_display(self._format_forage_number(TIMER_MAX_SECONDS), "")
                else:
                    self.chart_percent = None
                    self.timer_running = False
                    self.timer_started_at = None
                    self.timer_kind = None
                    self._show_stopped_timer()
                return
            if self.timer_kind == "gather":
                value = self.gather_start - elapsed
                if value > 0:
                    self.set_timer_display(str(value), "")
                elif value >= -TIMER_HOLD_AT_MAX_SECONDS:
                    self.chart_percent = None
                    self.set_timer_display("0", "")
                else:
                    self.chart_percent = None
                    self.timer_running = False
                    self.timer_started_at = None
                    self.timer_kind = None
                    self._show_stopped_timer()
                return
            if self.timer_kind == "ww_forage":
                value = self.ww_forage_start - elapsed_exact
                shown = math.floor(value)
                if shown > 0:
                    self.set_timer_display(self._format_forage_number(shown), "")
                elif value >= -TIMER_HOLD_AT_MAX_SECONDS:
                    self.chart_percent = None
                    self.set_timer_display(self._format_forage_number(0), "")
                else:
                    self.chart_percent = None
                    self.timer_running = False
                    self.timer_started_at = None
                    self.timer_kind = None
                    self._show_stopped_timer()
                return
            if self.timer_kind == "ww_rumble":
                value = ww_rumble_shown_seconds(elapsed_exact)
                self.set_timer_display(format_rumble_clock(value), rumble_insta_size(value), rumble=True)
                return
            if self.timer_kind == "standard":
                self.set_timer_display(format_rumble_clock(elapsed), "", rumble=True)
                return
            value = elapsed + CI_RUMBLE_START_SECONDS
            self.set_timer_display(format_rumble_clock(value), rumble_insta_size(value), rumble=True)
        finally:
            if self._plank_until:
                self._raise_plank_text()

    def tick_timer(self):
        self.update_timer_text()
        self.root.after(200, self.tick_timer)

    def _destroy_extra_window(self, attr):
        win = getattr(self, attr, None)
        if win is None:
            return
        try:
            if win.winfo_exists():
                try:
                    win.grab_release()
                except tk.TclError:
                    pass
                win.destroy()
        except tk.TclError:
            pass
        setattr(self, attr, None)

    def _clipboard_is_last_piece(self, current):
        pieces = self._paste_pieces or []
        if len(pieces) < 2:
            return False
        return clipboard_piece_index(current, pieces) == len(pieces) - 1

    def sync_paste_hook(self):
        try:
            current = clipboard_paste()
        except Exception:
            return
        pieces = self._paste_pieces or []
        if len(pieces) >= 2 and clipboard_piece_index(current, pieces) is not None:
            self._paste_hook_done = False
        should = bool(self.settings.get("step_split_on_paste")) and not self._paste_hook_done
        running = self._paste_hook_thread is not None and self._paste_hook_thread.is_alive()
        if should and not running:
            self._start_paste_hook()
        elif running and not should:
            self._stop_paste_hook()

    def _finish_last_piece_paste(self):
        self._paste_hook_done = True
        try:
            stored = clipboard_copy_then_paste("")
        except Exception:
            stored = ""
        self.set_by_us = stored
        self.last_seen = stored
        self._border_seen = stored
        self.refresh_copy_border(stored)
        self._stop_paste_hook()

    def _start_paste_hook(self):
        if _user32 is None:
            return
        thread = self._paste_hook_thread
        if thread is not None and thread.is_alive():
            return
        ready = threading.Event()
        self._paste_hook_stop = False
        self._ctrl_v_stroke = False
        thread = threading.Thread(target=self._paste_hook_loop, args=(ready,), daemon=True)
        self._paste_hook_thread = thread
        thread.start()
        ready.wait(1.0)

    def _stop_paste_hook(self):
        self._paste_hook_stop = True
        self._ctrl_v_stroke = False
        self._paste_advance_pending = False
        job = self._paste_advance_job
        self._paste_advance_job = None
        if job is not None:
            try:
                self.root.after_cancel(job)
            except tk.TclError:
                pass
        thread = self._paste_hook_thread
        thread_id = self._paste_hook_thread_id
        if thread is not None and thread.is_alive() and thread_id and _user32 is not None:
            _user32.PostThreadMessageW(thread_id, WM_QUIT, 0, 0)
            thread.join(0.5)
        if thread is None or not thread.is_alive():
            self._paste_hook_thread = None
            self._paste_hook_thread_id = 0
            self._paste_hook_handle = None
            self._paste_hook_proc = None

    def _paste_hook_loop(self, ready):
        if _user32 is None or _kernel32 is None:
            ready.set()
            return
        _user32.PeekMessageW(ctypes.byref(wintypes.MSG()), None, 0, 0, PM_NOREMOVE)
        self._paste_hook_thread_id = _kernel32.GetCurrentThreadId()

        def callback(nCode, wParam, lParam):
            try:
                if nCode >= 0 and not self._paste_hook_stop and wParam in (WM_KEYDOWN, WM_KEYUP):
                    info = ctypes.cast(lParam, ctypes.POINTER(_KBDLLHOOKSTRUCT)).contents
                    if info.vkCode == VK_V:
                        self._note_ctrl_v(wParam == WM_KEYUP)
            except Exception:
                pass
            handle = self._paste_hook_handle
            return _user32.CallNextHookEx(handle, nCode, wParam, lParam)

        proc = _LowLevelKeyboardProc(callback)
        self._paste_hook_proc = proc
        hook = _user32.SetWindowsHookExW(WH_KEYBOARD_LL, proc, None, 0)
        self._paste_hook_handle = hook
        ready.set()
        if not hook:
            self._paste_hook_proc = None
            return
        message = wintypes.MSG()
        while not self._paste_hook_stop:
            result = _user32.GetMessageW(ctypes.byref(message), None, 0, 0)
            if result == 0 or result == -1:
                break
            _user32.TranslateMessage(ctypes.byref(message))
            _user32.DispatchMessageW(ctypes.byref(message))
        _user32.UnhookWindowsHookEx(hook)
        self._paste_hook_handle = None
        self._paste_hook_proc = None

    def _note_ctrl_v(self, is_up):
        if not is_up:
            ctrl = bool(_user32.GetAsyncKeyState(VK_CONTROL) & 0x8000)
            alt = bool(_user32.GetAsyncKeyState(VK_MENU) & 0x8000)
            shift = bool(_user32.GetAsyncKeyState(VK_SHIFT) & 0x8000)
            self._ctrl_v_stroke = ctrl and not alt and not shift
            return
        stroke = self._ctrl_v_stroke
        self._ctrl_v_stroke = False
        if not stroke or self._paste_advance_pending or self._paste_hook_stop:
            return
        self._paste_advance_pending = True
        try:
            self._paste_advance_job = self.root.after(PASTE_ADVANCE_DELAY_MS, self._run_paste_advance)
        except tk.TclError:
            self._paste_advance_pending = False

    def _run_paste_advance(self):
        self._paste_advance_pending = False
        self._paste_advance_job = None
        if self._paste_hook_stop or not self.settings.get("step_split_on_paste"):
            return
        try:
            if not self.root.winfo_exists():
                return
        except tk.TclError:
            return
        if not self.settings.get("split_long_text"):
            return
        try:
            current = clipboard_paste()
        except Exception:
            return
        pieces = self._copy_pieces or []
        if len(pieces) < 2:
            if self._clipboard_is_last_piece(current):
                self._finish_last_piece_paste()
            return
        index = clipboard_piece_index(current, pieces)
        if index is None:
            if self._clipboard_is_last_piece(current):
                self._finish_last_piece_paste()
                return
            self.refresh_copy_border(current)
            self.sync_paste_hook()
            return
        if index + 1 >= len(pieces):
            self._finish_last_piece_paste()
            return
        self._put_clipboard(pieces[index + 1])

    def on_close(self):
        self._cancel_plank_jobs()
        self._plank_until = 0
        self._dismiss_start_new_confirm()
        self.hide_identical_tip()
        self._stop_paste_hook()
        self.watching = False
        self.chat_watching = False
        self.hide_tab_menu()
        self._destroy_extra_window("settings_window")
        self._destroy_extra_window("name_convert_window")
        if self._current_run_has_numbered_tabs():
            self.remember_finished_run()
        if self.settings.get("remember_window_size", False):
            self.store_window_size()
            save_settings(self.settings)
        self.root.destroy()



# Embedded alert sounds converted from Dnav_complete.ogg and plank_swabbie.ogg.
_EMBEDDED_SOUNDS = {
    "dnav": """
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
+393ny3Z
""",
    "plank": """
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
zO3MxTMeGSfH3MfcJz0nPd193X3IKsd8Gh5O7MlwF4JOZRhrGKuTp5Pnge2BbZV5lRlnSujVkR1r
NpqN8ARGmiJNyN9hmpnmvm1923aYd5hnt8xugb5ju3G7cVrDtAZ4hKBXPdB4oBFZCDj/woP53v3e
jV0e/Hs7iBRiuXe593PP5x6ctVQuleuS85Kzh6uHa5V7lfuo56iniDC4De7HzsfOWbZZtrOtZ1uh
2WDpWDp7lb1qU9mmMlWJquRu8d3iqNKo0p3lO8s3VG2ouq2+rdbV6mqRA9Td0N3wnsgn6omHDQ8b
zjWeazzbfLYZOWk9nD2cuxm7GTaejddR0lHSTdpNiu815PF9KPxQOJUzlZPsS/aFOEOc31q+tWha
NC3YAT9petIU1hzWDD83FqTQowxtGNogqBfUz9DN0MErv6NqR9W28m3lH5V9VHas/Fg58io9tZ7a
2obahoktE1ukVqkVZ0+v2+vGPr2UeOp56tng3oDVvhsZ4pgL4/3Wg9mDiTzuTFamP5cbnkpkg1+z
X7P/1fpX6wXjBeMr/Sv9Ge0ZbbYmW5NCDNUO1U7STdK11LXUzW6Y3VBgLDAeIv40/Glo1bfq19Wu
qw3ThmmNGqPmrfat9q7urq6uvq5+pGmkCR42nAeQj4u5YTTxyP3IfcF5wdnJ3skO79RC80Izvp/9
WUIWwpHlOOA54BnMHMzcxd7FnsaZ5s97SmAlsE74Tvj+cP/hfuJ44n+2nrKessJz98D+wI4LB7IM
cNA/5TuF46sP55TJzslO7N6g5XvV8qoF9x3kEzHaGG11tjobdFMcFofVldeVN0w4TPiZ+DOxTWKT
dA4kpJ2lA2UDZXlBeUHwEUwNmxoGzzgrhhUTGR8Z/zzheUIBMSR+SHz3mO4xf4f/HZ4XkheCHIxQ
fii/mdHMmOie6F7lWOXItmfbsU8aZB9k/5sIcYQ4hhOpBGazVbYqGzJDLtov2o+4jrhwJoKOr29g
30A8w3dE7Yi6lngtMatdVrte2b2yUzuldsojTnY82fH77O+zP8z6MGtQxqCMJelL0v9K/SvVnGxO
TkxKTApMCEyYGTsz9kXki0hoUFYHrw7+QvKF5DjvOA/vQuRZQ4u/xLHE7wnBzBe79K9ZX7N+5v3M
g+6WE8gJtMqssg3yDfLS0NLQdsp2SmQMLoxaGFUTWxMrTZImfZv2bdr0zOmZCJAvIn5s/2P7Xhm9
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
Qd7NFMUUBTqAbllvWT3vZMZNxguvF16+DF8G+gRxp2pvbG/cbNhsmGicaJxlmmWCju04cdNy0wKP
KPyXWwl6FVtb61vr4Qtf0Lig8WL9xfqeBDp/PhPwE+5p3NOIzG1PrzyBkIKK2opaeh1XVpZWlmL+
NrZ4bHFsUWzRysKVhbYiW9Hw8uHlCBWdJZsla1I0KdBLhl5Lt9atZRlZxiOWI5Z+jn4OZJK8Z71n
mb3N3h4NV0jfkAnSCVL0zASHBIeESkIlDaIGUZQgSjCRPZGd4c5wR9gibNPN081Wk9WEucX/rP+z
7rPts8GjDk8YNE4VRIm9xL7HuseKrHF4Envbe9s1DA0DmUzY++eF5YUdjD0YezflbkrPFj1boOt+
GcFvwW+RmZ6Z/iblTUr35O7JJ5JOJFmILSlbUg6lH0rHXm5f231tAzoGdPym0zedbB1sHR60fdB2
VKtRrbqmd01vTGxMRGZeYURhxFPpU+kyghPOCW9LzJfOl8aExYQhUwF5f22D2gYNkQyRQIjGFrPF
yHB47/feb0HQgqBn4c/Cx8aNjfsm5ZsUdaY682TWyayunbp2etLtSTdlD2WPK8SA7gO6z+s2D7aT
bkN6DOmxqueqnluJlB4pnu5qFH+eaXemXY+WPVoeTDqYdCTiSIQ8QB6AfGfs5hUsBesd8x1TSWxj
b2Pn8HJ4mA/C7wcvwgsC/d5i+gQJg4QvfV76cIkEoti32HeV3yq/6UHTg9xh7rCHEQ893hyIOW8E
3QjK88vzQw9vLaeW8wfjD0YnZycn5qj3iX8d/zr+5/6fG3nQ6Mrrze7t0dPGesV6YdHVz9LPgo6C
Pso+yp9lP8vCGsIa4urjsCqtryEkjZLG72TfyTrLO8vh/YBOHHk1tfW19fV19XXLiXwCM6A6WZ0M
fjRkrscb442YjfQhcIZBFwsy6FPkKXLkwc+rnFc5vHR46YGiA0UIvniX/y4fmVT3cu7l9P/Y/2PT
u6Z3T18/fb37xe4X3k+9n3738LuHS+4vub/13tZ73z/4/sGTx08e73+5/+XE9xPfN39q/hSaG5p7
Ju9M3lfiWu613KScpJyn2U+zT747+e7Rm0dvviP83/q/7feu37vt77e/f/PhzQf2Rzb+Nn0sJGo/
1H6QvJW8zXiR8WLu47mPGx80PkBhSjhx9cHVB1ceXXn09NnTZ/1f93894f2E98KPwo9/Ep8/fP4w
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
HD6sjR5bv39h5M+NFDfXr754nNcuP4UOsD3ikv/3SBhYdiNe70ocyN4jFy/GCUdrRkf988tPbzZX
Uj4l1gm/b8+d7Fx2zXHbm4Luro9uH56dD+R316PE7nX8e+51s6raE0ZeyJ7vPlHsfFh6HPD6IOJV
yynjVFeDTVz75gKEKXR8x7IW4Vv3XICVH3TE7bDyZuDf+1gU877uyAeMLLe23FkMnU6GS/osdioe
fDP46dFykb2/fTPiJt06urNxyuPjD/tsNq2ZJe0F4FzQU/rp/N97gPiD9d361zlvfs7On+rc37PH
itXalyKMtnnY1ePZBjZh9bQe/fh/6Sqds4bTP3nB9n7zFfyE794eJc0GCdfcuCK+4WKXNzc/jlCf
nZ1Ij+46QD4QHl+/CT9Y3Sv/J1+OX784287CqfYRty1OQr0dW8NwTP6yferrc4mvm/yDFyTf7Du9
lMe3Hwn7u3uJ3lzetc3t1771VGulumo993Q2LJFuyBmt12LFjTWbZ7fzpvLl9Pa9R5rVVC5Qfewl
LMv3aqYMe+Q7teelOJhONZefzofFZRfcvmdTrX9uzqN4lx10Lna/l653NTLfyeuaVRTOevvZ+mey
rc/6afp91dqqe++asu7yt83liU9nXcvprPc4FJt7hy2Xv/M7XrP8zTDm6oLbdxImtHxxr911Wr0r
++D7bF/B9tCsb/W68tV69u/f0T4ObnvMc/WDt9d63ztdTV//1UixSlJfjPd5v9/kdzjm1uarG5YL
OwfOCz3Pj1ovrmV9YdWdWwOudXbuGbehPtJ6zO4ZGPVZWTeO6djWKj+VHr7rkfYqobPNLizOazaT
Y/peXlNNe/esoRdhTMkz3H8xPvKTj4Rdv26keh2/WG9AMXp1t41zvad8d7Hue+8c/4spnAe2iB0K
VyDF3vWF03XHuvPmcmKfcfvk6m/3jCvXpF7ApPd5nk7TY+uPDt1zLKzpezah2x7b+jZ/V4zovcWk
i++43Vy6akxxSZovK4esX3LrW+2dxEb47Hy548TH3ZqVeNPr7zmSK18w0t412SDHiyu63BB6Wd91
9czl6yyXr5g7PvDat+KAtTMv1f+rq/ms+uOKrYqvkuKsZl8962Pb+DGuhzVZfpaP21ysPspnezuH
z2zMvL6W3vKBcslq02Fwy0nZvrJmzN0zZdXcw9i2RycuWxhYs9XbY2Fr9O0j1Sy87ML2wWUL5Lvs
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
ObxhaztjZvOMW+I49LqwgmRz9s5J3LpijWzGzr3Y/unt2/62SzZ3Th/vGPrZWrpluZrb27c8lWRz
zGcxb3vbxbFvpvvWyRcPr4d298C6a+r33LidHfcMV69Gv5/luGHjvtttK77qko0RnmGCK8UpzzhD
tywPYvdyv+dZxVtK1xdXL4/fvpnl/CXhOi/lC9uLX83uruuUE98+tf7d5es8q7/duvneL8j7HFls
fOdZL88u3Xo26745tbsnRFz0284Uk9QbtJh9/XC+v9e3H+y939PGTi/J93mFvCW8x52zsLPsiwdu
e7H4zc0B2r7vO6Z9c37rxiLy/2HxN06wfO/t9W3e1s7c2hktt36tXnWMndt1xxBrR95cD/+9H87u
cVFssXXznY9zY3p3LWz1NqxsccPsdFzEtaXFJ3c9/p6zuzwgx342uyRMfTnhd8125yxvT2c57Es9
WuXDmw90/Jf6N/jE/H/9ets3c8fkuydzvnn5tjcWXr5y17NuPn14Qt+vucBbG1xpFnj4xurqM77x
zkrZ3padRbK8/q3BhdM/63Vbjvc9O/stwfrXZux+B7edeAnLbX0txvgM43+GSS33Ps5B8cs9l+Lm
rC3mtvMHFj9/SV7iNS/ef3Pl7vy9uKAYJ5u1+Ee2wWvXLrS3U/jMnsN88T07KXvebKPOT/lCuP/G
aVsn2B6CvX7O+e538Qw3vnHDjRnKKXYmUjHD3RexnNXwr5uH9lavkN0/fdf52p3tycjuZAP2e6wN
WxzuJeztnrHzUs9YcvfBNLfuroPe/SrV2rfOvpj84gd3beb2zzdu8GxPhORVtbibN/wM77p1aGPU
6net7/ZiuGu9K8+u7bO+np0BlR27OUwb91Rb6PuvPen3NDt2647VHLtuN/abfa2WXby9fUZvqdx9
VMXl+e1n899e8jevij3z8fdctZe4YG96QaqXtNZujtjW8NtfY7H17cu763R3r/ddP9vznNw9d9/2
CnnW3/mqNb/ybP+W+PPFbRun7TzSneO09dNvfkH6Pskz3ks8uZdw7Y1R43EuXhW+1/e4cch0aWu+
2wN79xLc8WuY/rM+mWf7RN1ck2bOuN7tvXXrQutqceHdj2/9zT0T77YZ+zufzYO9eZDL79i+yjuv
2xpZmFuzsXY/0cWLFqdffspdn9u9Rp9JsWy1ssX23uOSML3tadu+6pdqZVsjeNVsxK2zr526+/vu
/Z7y36+yDdvjeePiu15fmrG6dZyNr7YWfWNl+9zWxpoBvT1u7ffSzKbNP7c/ezGqnRVL12+8eb/z
rYfLn73nqjbjbvG15l30/RY7eyk37jvW/333FcbJW/v4jBtz1+rWnm1tsF753Vtr+S0bAz2LbYth
79jyVXHJ3f/9LD55h5Fns65uufPwnQ9dH14YWxj85sXhZe3Psnu0PMPJb3xcnv0fAe7BQgk=
""",
}

if __name__ == "__main__":
    root = tk.Tk()
    app = App(root)
    root.protocol("WM_DELETE_WINDOW", app.on_close)
    root.mainloop()
