#!/usr/bin/env python3

# -*- coding: utf-8 -*-

"""
Ultimate HiFi Audio Player v4.8.5 – Multi-Format + USB-DAC Support + AAC/MP4/DSF Streaming
CHANGES in v4.8.5:
✓ USB mode: PCM (WAV/FLAC/...) and DoP now go through the same ALSA hw: engine as native DSD
  (exact file format and rate, 500 ms buffer, no PortAudio); PortAudio stays as fallback and is
  always used on macOS. Switch: --pcm-backend auto|alsa|portaudio

CHANGES in v4.8.4:
✓ Native DSD: ALSA device found automatically (tries hw:CARD=<id>,DEV=<n> before hw:<n>,<m>)
✓ DSF: ID3v2 tag in front of the file tolerated; error message shows what the file starts with
  (DSDIFF .dff recognised); a bad DSF is reported once instead of retrying as DoP

CHANGES in v4.8.3:
✓ New option --alsa-device NAME (e.g. hw:CARD=iDSD,DEV=0) for native DSD

CHANGES in v4.8.2:
✓ Native-DSD diagnostics: failure message lists the formats/rates the ALSA device really offers;
  new option --probe-alsa [hw:X,Y]

CHANGES in v4.8.1:
✓ USB mode: DSF files are played as NATIVE DSD (ALSA DSD_U32/U16/U8 formats, same as MPD's
  dsd_native) when the DAC offers it; DoP remains as fallback (USB_DAC_CONFIG["dsd_mode"])

CHANGES in v4.8.0:
✓ DSF/DoP rewritten: spec-conform DSF header parsing (sample count / block size), LSB-first
  bit reversal, correct DoP byte order, exact Content-Length, DoP lead-in/out silence,
  DSD64/128/256 (and 48 kHz family) support; missing extract_dsf_blocks() restored
✓ USB direct mode: streaming (no whole-file float32 in RAM), native integer sample format,
  PortAudio dither and clipping off, native sample rate only (no resampling), prefers ALSA hw: devices
✓ USB direct mode: DSF played as DoP; playback in its own thread so stop/next/previous work
  immediately; Play All also advances in USB mode
✓ WAV header size fields clamped for >4 GiB virtual files

NEW FEATURES in v4.7.0:
✓ AAC/MP4 on-the-fly decoding via faad2 (no ffmpeg, no CoreAudio)
✓ DSF to DoP conversion and streaming as virtual WAV resources
✓ Smart Content-Length computation via mutagen probing
✓ USB-DAC Direct Playback (soundfile-based, future-proof, no AIFC)
✓ Automatic Detection of Compatible USB DACs
✓ Mode Switching (UPnP Network ↔ USB Direct)
✓ Fallback Support (UPnP → USB when renderer unavailable)

ENHANCEMENTS:
	•	Multi-format support (MP3, FLAC, WAV, AIFF, AAC, M4A, MP4, DSF)
	•	Intelligent format recognition with virtual resource mapping
	•	DIDL-Lite metadata with format-specific protocolInfo variants
	•	Optional metadata extraction using mutagen (ID3, MP4, Vorbis)
	•	Four fallback variants per format for DAC compatibility
	•	Fully backward compatible with v4.6.3

DEPENDENCIES:
	•	faad2 CLI: brew install faad2 (macOS) or apt install faad2 (Linux)
	•	soundfile, sounddevice (for USB playback)
	•	mutagen (optional, for metadata)

USAGE (UPnP): python3 hifi_player_v4_8_5.py --dir /path/to/music/ 
	
"""

import argparse
import http.server
import subprocess
import mimetypes
import os
import re
import shlex
import socket
import socketserver
import threading
import time
import urllib.request
import urllib.parse
import xml.etree.ElementTree as ET
from urllib.parse import urljoin
from xml.sax.saxutils import escape
import soundfile as sf
import struct
import numpy as np
import sys
import sounddevice as sd
from tqdm import tqdm
from io import BytesIO
from queue import Queue, Empty
from dataclasses import dataclass
from enum import Enum
from collections import deque

# Optional dependencies
try:
    import mutagen
    from mutagen.mp3 import MP3
    from mutagen.m4a import M4A
    from mutagen.flac import FLAC
    MUTAGEN_SUPPORT = True
except ImportError:
    MUTAGEN_SUPPORT = False
    print("[INFO] mutagen not installed - limited metadata support for MP3/M4A/FLAC")

# USB device queryability check
try:
    sd.query_devices()
    USB_DEVICES_QUERYABLE = True
except Exception:
    USB_DEVICES_QUERYABLE = False
    print("[INFO] USB device enumeration not available")

# =====================================================================
# SECTION 1: Audio Format Configuration (v4.6.2 BASE)
# =====================================================================

AUDIO_FORMAT_CONFIG = {
    "mp3": {
        "mime_types": ["audio/mpeg", "audio/mp3"],
        "protocol_info_variants": [
            "http-get:*:audio/mpeg:DLNA.ORG_PN=MP3",
            "http-get:*:audio/mpeg:DLNA.ORG_PN=MP3X",
            "http-get:*:audio/mp3:*",
            "http-get:*:audio/mpeg:*"
        ],
        "requires_metadata_extraction": True
    },
    "m4a": {
        "mime_types": ["audio/m4a", "audio/aac"],
        "protocol_info_variants": [
            "http-get:*:audio/m4a:DLNA.ORG_PN=AAC_ISO",
            "http-get:*:audio/aac:DLNA.ORG_PN=AAC_ISO",
            "http-get:*:audio/vnd.dlna.adts:DLNA.ORG_PN=AAC_ADTS",
            "http-get:*:audio/m4a:*"
        ],
        "requires_metadata_extraction": True
    },
    "flac": {
        "mime_types": ["audio/flac"],
        "protocol_info_variants": ["http-get:*:audio/flac:*"],
        "requires_metadata_extraction": True
    },
    "dsf": {
        "mime_types": ["audio/vnd.sony.dsf", "audio/dsf"],
        "protocol_info_variants": [
            "http-get:*:audio/vnd.sony.dsf:*",
            "http-get:*:audio/dsf:*"
        ],
        "requires_metadata_extraction": True
    },
    "wav": {
        "mime_types": ["audio/wav", "audio/x-wav"],
        "protocol_info_variants": [
            "http-get:*:audio/wav:DLNA.ORG_PN=LPCM",
            "http-get:*:audio/x-wav:DLNA.ORG_PN=LPCM",
            "http-get:*:audio/wav:*",
            "http-get:*:audio/x-wav:*"
        ],
        "requires_metadata_extraction": False
    },
    "aiff": {
        "mime_types": ["audio/aiff", "audio/x-aiff"],
        "protocol_info_variants": ["http-get:*:audio/wav:DLNA.ORG_PN=LPCM"],
        "requires_metadata_extraction": False
    }
}

# =====================================================================
# SECTION 1.5: USB-DAC Configuration (v4.6.3 NEW - soundfile based)
# =====================================================================

USB_DAC_CONFIG = {
    "auto_detect": True,
    "preferred_names": ["iFi", "Pro iDSD", "XMOS"],
    "fallback_to_usb": True,
    "usb_buffer_frames": 4096,
    # DSF playback in USB mode: "auto" = native DSD via ALSA if the DAC offers it, else DoP;
    # "native" = native DSD only; "dop" = always DoP (PortAudio / Core Audio)
    "dsd_mode": "auto",
    # Optional ALSA device for native DSD, e.g. "hw:2,0" or "hw:CARD=Signature,DEV=0".
    # None = derived from the PortAudio device name.
    "alsa_device": None,
    # PCM / DoP output in USB mode: "auto" = ALSA hw: direct (same engine as native DSD),
    # falling back to PortAudio; "alsa" = ALSA only; "portaudio" = PortAudio only (macOS always)
    "pcm_backend": "auto",
}

class PlaybackMode(Enum):
    """Playback mode enumeration"""
    UPNP_NETWORK = 1
    USB_DIRECT = 2

# =====================================================================
# SECTION 1.7: USB Command Types (v4.6.3 USB PLAYBACK ENGINE)
# =====================================================================

class USBCommandType(Enum):
    """USB-specific command types"""
    PLAY = 1
    NEXT = 2
    PREVIOUS = 3
    STOP = 4
    PLAY_ALL = 5
    PAUSE = 6
    QUIT = 7

# =====================================================================
# SECTION 2: Threading Architecture (v4.6.1 + v4.6.2 enhancements)
# =====================================================================

class CommandType(Enum):
    """User command types"""
    PLAY = 1
    PAUSE = 2
    STOP = 3
    NEXT = 4
    PREVIOUS = 5
    SET_TRACK = 6
    QUIT = 7

@dataclass
class Command:
    """Command with timestamp for debouncing"""
    type: CommandType
    args: dict = None
    timestamp: float = None

    def __post_init__(self):
        if self.timestamp is None:
            self.timestamp = time.time()

class SharedState:
    """Thread-safe shared state with Play All support + USB mode"""

    def __init__(self):
        self._lock = threading.Lock()
        self.state = {
            'position': 0,
            'duration': 0,
            'is_playing': False,
            'current_track_idx': 0,
            'current_track_name': '',
            'transport_state': 'STOPPED',
            'last_update': 0,
            'error': None,
            'play_all_enabled': False,
            'play_all_start_idx': 0,
            'last_position': 0,
            'total_tracks': 0,
            'track_started': False,
            'track_start_time': 0,
            # USB-specific state
            'playback_mode': PlaybackMode.UPNP_NETWORK,
            'usb_device_index': None,
            'usb_device_name': '',
        }

    def get(self, key):
        with self._lock:
            return self.state.get(key)

    def set(self, key, value):
        with self._lock:
            self.state[key] = value

    def update(self, updates_dict):
        with self._lock:
            self.state.update(updates_dict)

    def get_all(self):
        with self._lock:
            return self.state.copy()

class DebouncedQueue:
    """Queue with debouncing for rapid user input"""

    def __init__(self, debounce_ms=100):
        self.queue = deque()
        self.debounce_ms = debounce_ms / 1000.0
        self.last_command_time = 0
        self._lock = threading.Lock()

    def put(self, command):
        with self._lock:
            now = time.time()
            if (self.queue and
                self.queue[-1].type == command.type and
                now - self.last_command_time < self.debounce_ms):
                return

            self.queue.append(command)
            self.last_command_time = now

    def get(self, block=True, timeout=None):
        start_time = time.time()
        while True:
            with self._lock:
                if self.queue:
                    return self.queue.popleft()

            if not block:
                raise Empty

            if timeout and (time.time() - start_time) >= timeout:
                raise Empty

            time.sleep(0.01)

# Global instances
SHARED_STATE = SharedState()
COMMAND_QUEUE = DebouncedQueue(debounce_ms=100)

# =====================================================================
# SECTION 3: Audio Format Utilities (v4.6.2 BASE)
# =====================================================================

def get_format_from_extension(filename):
    """Detect audio format from file extension"""
    ext = os.path.splitext(filename)[1].lower()
    ext_map = {
        '.mp3': 'mp3',
        '.m4a': 'm4a',
        '.aac': 'm4a',
        '.mp4': 'm4a',
        '.flac': 'flac',
        '.dsf': 'dsf',
        '.wav': 'wav',
        '.aif': 'aiff',
        '.aiff': 'aiff'
    }
    return ext_map.get(ext, None)

def extract_metadata(filepath):
    """Extract metadata from audio file using mutagen (v4.6.2 NEW)"""
    if not MUTAGEN_SUPPORT:
        return None
    
    try:
        audio = mutagen.File(filepath)
        if audio is None:
            return None
        
        metadata = {
            'duration': float(audio.info.length) if hasattr(audio.info, 'length') else 0,
            'title': str(audio.get('TIT2', audio.get('title', 'Unknown'))).strip('[]'),
            'album': str(audio.get('TALB', audio.get('album', 'Unknown'))).strip('[]'),
            'artist': str(audio.get('TPE1', audio.get('artist', 'Unknown'))).strip('[]'),
        }
        return metadata
    except Exception:
        return None

def format_duration(seconds):
    """Format seconds to HH:MM:SS.mmm (v4.6.2 NEW)"""
    if seconds <= 0:
        return "0:00:00.000"
    hours = int(seconds // 3600)
    minutes = int((seconds % 3600) // 60)
    secs = seconds % 60
    return f"{hours}:{minutes:02d}:{secs:06.3f}"

def get_file_size(filepath):
    """Get file size in bytes (v4.6.2 NEW)"""
    try:
        return os.path.getsize(filepath)
    except Exception:
        return 0

def get_protocol_info_for_format(format_type, index=0):
    """Get protocolInfo for given format (with fallback variants) (v4.6.2 NEW)"""
    if format_type not in AUDIO_FORMAT_CONFIG:
        return None
    
    variants = AUDIO_FORMAT_CONFIG[format_type]['protocol_info_variants']
    if index < len(variants):
        return variants[index]
    return variants[-1] if variants else None

def get_mime_type_for_format(format_type):
    """Get primary MIME type for format (v4.6.2 NEW)"""
    if format_type not in AUDIO_FORMAT_CONFIG:
        return "application/octet-stream"
    
    mime_types = AUDIO_FORMAT_CONFIG[format_type]['mime_types']
    return mime_types[0] if mime_types else "application/octet-stream"

# =====================================================================
# SECTION 3.2: AAC/MP4 Streaming via faad2 (v4.7.0 NEW)
# =====================================================================

def _build_wav_header(num_channels: int, sample_rate: int, bits_per_sample: int, data_bytes_len: int) -> bytes:
    """Build WAV file header with proper RIFF structure"""
    byte_rate = sample_rate * num_channels * ((bits_per_sample + 7) // 8)
    block_align = num_channels * ((bits_per_sample + 7) // 8)
    header = b""
    header += b"RIFF"
    header += struct.pack("<I", min(36 + data_bytes_len, 0xFFFFFFFF))
    header += b"WAVE"
    header += b"fmt "
    header += struct.pack("<I", 16)               # PCM fmt chunk length
    header += struct.pack("<H", 1)                # PCM
    header += struct.pack("<H", num_channels)
    header += struct.pack("<I", sample_rate)
    header += struct.pack("<I", byte_rate)
    header += struct.pack("<H", block_align)
    header += struct.pack("<H", bits_per_sample)
    header += b"data"
    header += struct.pack("<I", min(data_bytes_len, 0xFFFFFFFF))
    return header

def _probe_aac_mp4_via_mutagen(path: str):
    """
    Probe channels, samplerate, and duration for AAC in MP4/M4A/ADTS using mutagen (if available).
    Returns (channels, samplerate, duration_seconds) or (None, None, None) on failure.
    """
    if not MUTAGEN_SUPPORT:
        return None, None, None
    try:
        audio = mutagen.File(path)
        if audio and hasattr(audio, "info"):
            ch = getattr(audio.info, "channels", None)
            sr = getattr(audio.info, "sample_rate", None) or getattr(audio.info, "samplerate", None)
            dur = getattr(audio.info, "length", None)
            return ch, sr, dur
    except Exception:
        pass
    return None, None, None

def stream_aac_mp4_as_wav_via_faad(self, candidate_path: str):
    """
    HTTP handler helper: decode AAC/MP4/M4A to PCM with faad2 and stream as WAV.
    - Computes Content-Length when possible (mutagen).
    - Emits our own WAV header, then raw PCM frames from faad ("-f 2").
    """
    ch, sr, dur = _probe_aac_mp4_via_mutagen(candidate_path)
    if not (ch and sr and dur):
        ch = ch or 2
        sr = sr or 44100
        dur = dur or None
    
    bits_per_sample = 16
    bytes_per_frame = ch * (bits_per_sample // 8)
    
    if dur is not None:
        total_frames = int(dur * sr)
        data_len = total_frames * bytes_per_frame
        header = _build_wav_header(ch, sr, bits_per_sample, data_len)
        self.send_response(200)
        self.send_header('Content-Type', 'audio/wav')
        self.send_header('Content-Length', str(44 + data_len))
        self.send_header('Accept-Ranges', 'bytes')
        self.end_headers()
        self.wfile.write(header)
        self.wfile.flush()
    else:
        header = _build_wav_header(ch, sr, bits_per_sample, 0xFFFFFFFF)
        self.send_response(200)
        self.send_header('Content-Type', 'audio/wav')
        self.send_header('Accept-Ranges', 'bytes')
        self.end_headers()
        self.wfile.write(header)
        self.wfile.flush()
    
    cmd = ["faad", "-q", "-f", "2", "-o", "-", candidate_path]
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    
    CHUNK = 65536
    try:
        while True:
            buf = proc.stdout.read(CHUNK)
            if not buf:
                break
            self.wfile.write(buf)
            self.wfile.flush()
    except (BrokenPipeError, ConnectionResetError):
        pass
    finally:
        try:
            proc.stdout.close()
        except Exception:
            pass
        try:
            if proc.stderr:
                proc.stderr.close()
        except Exception:
            pass
        proc.wait()

# =====================================================================
# SECTION 3.3: DSF to DoP Conversion (v4.8.0 - rewritten per DSF spec)
# =====================================================================

class DSFParseError(Exception):
    pass

# DoP (DSD over PCM) constants
DOP_MARKERS = (0x05, 0xFA)      # alternate every PCM frame
DOP_SILENCE_BYTE = 0x69         # DSD digital silence pattern
DOP_VALID_RATES = (176400, 192000, 352800, 384000, 705600, 768000)

# Lookup table: reverse the bit order of a byte (DSF is usually LSB-first, DoP needs MSB-first)
_BITREV = np.array([int('{:08b}'.format(i)[::-1], 2) for i in range(256)], dtype=np.uint8)


@dataclass
class DSFInfo:
    channels: int
    dsd_rate: int            # 1-bit sample rate, e.g. 2822400 for DSD64
    lsb_first: bool          # DSF "bits per sample": 1 = LSB first, 8 = MSB first
    sample_count: int        # 1-bit samples per channel
    block_size: int          # bytes per channel per block
    data_offset: int         # file offset of first audio byte
    data_size: int           # audio payload bytes in file (incl. block padding)

    @property
    def bytes_per_channel(self) -> int:
        return min((self.sample_count + 7) // 8, self.data_size // max(self.channels, 1))

    @property
    def dop_rate(self) -> int:
        return self.dsd_rate // 16

    @property
    def content_frames(self) -> int:
        # one DoP frame carries 16 DSD bits (2 bytes) per channel
        return (self.bytes_per_channel + 1) // 2

    @property
    def lead_frames(self) -> int:
        # 50 ms of DoP-marked DSD silence before/after the music so the DAC can lock
        return self.dop_rate // 20

    @property
    def total_frames(self) -> int:
        return self.lead_frames + self.content_frames + self.lead_frames

    @property
    def duration_s(self) -> float:
        return self.content_frames / float(self.dop_rate)


def parse_dsf_info(fp) -> DSFInfo:
    """Parse a DSF file header according to the Sony DSF specification v1.01.

    Layout: 'DSD ' chunk (28 bytes) | 'fmt ' chunk (52 bytes) | 'data' chunk.
    fmt body: version, format id, channel type, channel count, sampling frequency,
    bits per sample (u32 each), sample count per channel (u64), block size per
    channel (u32), reserved (u32).
    An ID3v2 tag in front of the file (written by some taggers) is skipped.
    """
    fp.seek(0)
    pre = fp.read(10)
    base = 0
    if len(pre) == 10 and pre[:3] == b"ID3":
        size = ((pre[6] & 0x7F) << 21) | ((pre[7] & 0x7F) << 14) | ((pre[8] & 0x7F) << 7) | (pre[9] & 0x7F)
        base = 10 + size + (10 if pre[5] & 0x10 else 0)      # +10 if an ID3 footer is present
    fp.seek(base)
    head = fp.read(28)
    if len(head) < 28 or head[:4] != b"DSD ":
        if head[:4] == b"FRM8":
            raise DSFParseError("This is a DSDIFF (.dff) file with a .dsf name; only DSF is supported")
        raise DSFParseError(f"Not a DSF file (file starts with {pre[:8]!r}, expected b'DSD ')")
    dsd_chunk_size = struct.unpack("<Q", head[4:12])[0]

    fp.seek(base + dsd_chunk_size)
    fmt_head = fp.read(12)
    if len(fmt_head) < 12 or fmt_head[:4] != b"fmt ":
        raise DSFParseError("Expected 'fmt ' chunk")
    fmt_size = struct.unpack("<Q", fmt_head[4:12])[0]
    body = fp.read(fmt_size - 12)
    if len(body) < 36:
        raise DSFParseError(f"fmt chunk too small: {len(body)} bytes")

    (version, format_id, channel_type, channels, dsd_rate, bits_per_sample,
     sample_count, block_size) = struct.unpack("<IIIIIIQI", body[:36])

    if format_id != 0:
        raise DSFParseError(f"Unsupported DSF format id {format_id} (only raw DSD)")
    if bits_per_sample not in (1, 8):
        raise DSFParseError(f"Unsupported DSF bits-per-sample {bits_per_sample}")
    if channels != 2:
        raise DSFParseError(f"Only stereo DSF is supported (found {channels} channels)")
    if block_size <= 0 or block_size % 2:
        raise DSFParseError(f"Unexpected DSF block size {block_size}")
    if dsd_rate % 16 or (dsd_rate // 16) not in DOP_VALID_RATES:
        raise DSFParseError(f"Unsupported DSD rate {dsd_rate} Hz")

    fp.seek(base + dsd_chunk_size + fmt_size)
    data_head = fp.read(12)
    if len(data_head) < 12 or data_head[:4] != b"data":
        raise DSFParseError("Expected 'data' chunk")
    data_size = struct.unpack("<Q", data_head[4:12])[0] - 12
    data_offset = fp.tell()

    return DSFInfo(channels=channels, dsd_rate=dsd_rate, lsb_first=(bits_per_sample == 1),
                   sample_count=sample_count, block_size=block_size,
                   data_offset=data_offset, data_size=data_size)


def extract_dsf_blocks(fp, info: DSFInfo, groups_per_read: int = 8):
    """Yield DSD audio as uint8 arrays of shape (channels, n_bytes), file bit order.

    DSF stores audio as consecutive block groups; every group holds one block of
    `block_size` bytes per channel (ch0, ch1, ...). The last group is zero padded,
    so the output is trimmed to the real sample count.
    """
    ch, blk = info.channels, info.block_size
    remaining = info.bytes_per_channel
    fp.seek(info.data_offset)
    while remaining > 0:
        raw = fp.read(blk * ch * groups_per_read)
        groups = len(raw) // (blk * ch)
        if groups == 0:
            break                                  # truncated file
        arr = np.frombuffer(raw[:groups * blk * ch], dtype=np.uint8).reshape(groups, ch, blk)
        arr = arr.transpose(1, 0, 2).reshape(ch, groups * blk)
        n = min(arr.shape[1], remaining)
        yield arr[:, :n]
        remaining -= n


def _dop_pack(dsd: np.ndarray, frame0: int) -> np.ndarray:
    """Pack MSB-first DSD bytes (channels, 2*frames) into 24-bit DoP frames.

    Returns uint8 (frames, channels, 3) in little-endian sample byte order:
    [low byte = later DSD byte, middle = earlier DSD byte, high = marker].
    """
    ch, n = dsd.shape
    frames = n // 2
    older, newer = dsd[:, 0::2], dsd[:, 1::2]
    out = np.empty((frames, ch, 3), dtype=np.uint8)
    out[:, :, 0] = newer.T
    out[:, :, 1] = older.T
    parity = (np.arange(frames) + frame0) & 1
    marker = np.where(parity == 0, DOP_MARKERS[0], DOP_MARKERS[1]).astype(np.uint8)
    out[:, :, 2] = marker[:, None]
    return out


def iter_dsf_dop_frames(dsf_path: str, info: DSFInfo = None):
    """Yield DoP as uint8 arrays (frames, channels, 3); exactly info.total_frames in total."""
    with open(dsf_path, "rb") as fp:
        if info is None:
            info = parse_dsf_info(fp)
        ch = info.channels
        idx = 0

        lead = np.full((ch, info.lead_frames * 2), DOP_SILENCE_BYTE, dtype=np.uint8)
        yield _dop_pack(lead, idx)
        idx += info.lead_frames

        content_end = info.lead_frames + info.content_frames
        carry = None
        for blk in extract_dsf_blocks(fp, info):
            if info.lsb_first:
                blk = _BITREV[blk]                 # -> oldest bit in the MSB, as DoP requires
            if carry is not None:
                blk = np.concatenate([carry, blk], axis=1)
                carry = None
            if blk.shape[1] % 2:
                carry, blk = blk[:, -1:], blk[:, :-1]
            if blk.shape[1]:
                yield _dop_pack(blk, idx)
                idx += blk.shape[1] // 2
        if carry is not None:                      # odd final byte: pad with DSD silence
            pad = np.full((ch, 1), DOP_SILENCE_BYTE, dtype=np.uint8)
            yield _dop_pack(np.concatenate([carry, pad], axis=1), idx)
            idx += 1
        if idx < content_end:                      # truncated file: keep declared length exact
            fill = np.full((ch, (content_end - idx) * 2), DOP_SILENCE_BYTE, dtype=np.uint8)
            yield _dop_pack(fill, idx)
            idx = content_end

        tail = np.full((ch, info.lead_frames * 2), DOP_SILENCE_BYTE, dtype=np.uint8)
        yield _dop_pack(tail, idx)


def dsf_to_dop_pcm_chunks(dsf_path: str):
    """Yield (24-bit little-endian stereo PCM bytes, dop_rate, total_payload_bytes).

    The HTTP handler wraps this in a WAV header; total_payload_bytes is exact
    so Content-Length is always correct.
    """
    with open(dsf_path, "rb") as fp:
        info = parse_dsf_info(fp)
    total_payload = info.total_frames * info.channels * 3
    for frames in iter_dsf_dop_frames(dsf_path, info):
        yield frames.tobytes(), info.dop_rate, total_payload


def filesize_bytes_dsf_as_dop_wav(dsf_path: str) -> int:
    """Exact size of the virtual DoP WAV (44-byte header + payload) for DIDL / Content-Length."""
    with open(dsf_path, "rb") as fp:
        info = parse_dsf_info(fp)
    return 44 + info.total_frames * info.channels * 3


# =====================================================================
# SECTION 3.5: USB-DAC Detection & Playback (v4.6.3 NEW - soundfile based)
# =====================================================================

def list_usb_dacs(debug=False):
    """List all available USB audio output devices (soundfile compatible)"""
    if not USB_DEVICES_QUERYABLE:
        return []
    
    try:
        devices = sd.query_devices()
        dacs = []
        
        for idx, device in enumerate(devices):
            if device['max_output_channels'] >= 2:
                dac_info = {
                    'index': idx,
                    'name': device['name'],
                    'channels': device['max_output_channels'],
                    'sample_rate': int(device['default_samplerate']),
                    'hostapi': sd.query_hostapis(device['hostapi'])['name']
                }
                dacs.append(dac_info)
                if debug:
                    print(f"[USB] Device {idx}: {device['name']}")
        
        return dacs
    except Exception as e:
        if debug:
            print(f"[USB] Error querying devices: {e}")
        return []

def find_dac(debug=False):
    """Auto-detect compatible DAC (soundfile compatible)"""
    try:
        devices = sd.query_devices()
        preferred_keywords = USB_DAC_CONFIG.get("preferred_names", [])
        
        # First pass: exact match on preferred names
        matches = []
        for idx, device in enumerate(devices):
            name_lower = device['name'].lower()
            if device['max_output_channels'] < 2:
                continue
            if any(k.lower() in name_lower for k in preferred_keywords):
                matches.append((idx, device))
        if matches:
            # prefer direct ALSA hardware devices ("hw:") over plug/default layers
            matches.sort(key=lambda m: 0 if 'hw:' in m[1]['name'].lower() else 1)
            idx, device = matches[0]
            if debug:
                print(f"[USB] Found: {device['name']} at index {idx}")
            return idx, device
        
        # Fallback: any stereo+ output device (skip defaults)
        for idx, device in enumerate(devices):
            if (device['max_output_channels'] >= 2 and 
                'default' not in device['name'].lower() and
                'built' not in device['name'].lower()):
                if debug:
                    print(f"[USB] Auto-fallback: {device['name']} at index {idx}")
                return idx, device
        
        return None, None
    except Exception as e:
        if debug:
            print(f"[USB] DAC detection error: {e}")
        return None, None

# ---------------------------------------------------------------------
# Streaming, bit-perfect USB playback (v4.8.0)
#   * data is streamed in small blocks (no whole-file float32 in RAM)
#   * samples are handed to PortAudio in the file's native integer format
#     (int16 / int32), with PortAudio dither and clipping switched off
#   * the stream is opened at the file's native sample rate; if the device
#     does not accept it, playback fails visibly instead of being resampled
#   * DSF files are played as DoP (24-bit marker frames in int32 words)
#   * playback runs in its own thread, so stop / next / previous work at once
# ---------------------------------------------------------------------

_USB_LOCK = threading.Lock()
_USB_CURRENT = {"thread": None, "stop": None}

_SF_SUBTYPE_TO_DTYPE = {
    'PCM_S8': 'int16', 'PCM_U8': 'int16', 'PCM_16': 'int16',
    'PCM_24': 'int32', 'PCM_32': 'int32',
    'FLOAT': 'float32', 'DOUBLE': 'float32',
}


class _SoundFileSource:
    """Streams a file via libsndfile in its native integer format."""

    def __init__(self, filepath):
        self._f = sf.SoundFile(filepath)
        self.samplerate = self._f.samplerate
        self.channels = self._f.channels
        self.dtype = _SF_SUBTYPE_TO_DTYPE.get(self._f.subtype, 'int32')
        self.bits = {'PCM_S8': 16, 'PCM_U8': 16, 'PCM_16': 16, 'PCM_24': 24}.get(self._f.subtype, 32)
        self.total_frames = self._f.frames
        self.lead_frames = 0
        self.description = f"{self._f.format}/{self._f.subtype}"

    def read(self, n):
        data = self._f.read(n, dtype=self.dtype, always_2d=True)
        return data if len(data) else None

    def close(self):
        self._f.close()


class _ArraySource:
    """Fully decoded float32 audio (fallback for AAC/M4A/MP3 when libsndfile can't read them)."""

    def __init__(self, data, samplerate, description):
        self._data = np.ascontiguousarray(data, dtype=np.float32)
        self._pos = 0
        self.samplerate = int(samplerate)
        self.channels = self._data.shape[1]
        self.dtype = 'float32'
        self.bits = 32
        self.total_frames = len(self._data)
        self.lead_frames = 0
        self.description = description

    def read(self, n):
        chunk = self._data[self._pos:self._pos + n]
        self._pos += len(chunk)
        return chunk if len(chunk) else None

    def close(self):
        self._data = None


class _DopSource:
    """DSF -> DoP, delivered as 24-bit marker words left-justified in int32."""

    def __init__(self, filepath):
        with open(filepath, "rb") as fp:
            self.info = parse_dsf_info(fp)
        self.samplerate = self.info.dop_rate
        self.channels = self.info.channels
        self.dtype = 'int32'
        self.bits = 24
        self.total_frames = self.info.content_frames
        self.lead_frames = self.info.lead_frames
        self.description = f"DSF -> DoP @ {self.info.dop_rate} Hz (DSD{self.info.dsd_rate // (44100 if self.info.dsd_rate % 44100 == 0 else 48000)})"
        self._it = iter_dsf_dop_frames(filepath, self.info)
        self._buf = np.empty((0, self.channels), dtype=np.int32)

    @staticmethod
    def _to_int32(frames3):
        n, ch, _ = frames3.shape
        wide = np.zeros((n, ch, 4), dtype=np.uint8)
        wide[:, :, 1:] = frames3                      # 24-bit sample in the upper 3 bytes
        return wide.view('<i4').reshape(n, ch).astype(np.int32, copy=False)

    def read(self, n):
        while len(self._buf) < n:
            try:
                self._buf = np.concatenate([self._buf, self._to_int32(next(self._it))])
            except StopIteration:
                break
        if not len(self._buf):
            return None
        out, self._buf = self._buf[:n], self._buf[n:]
        return out

    def close(self):
        self._it.close()


def _open_usb_source(filepath, debug=False):
    if filepath.lower().endswith('.dsf'):
        return _DopSource(filepath)
    try:
        return _SoundFileSource(filepath)
    except Exception as sf_error:
        if filepath.lower().endswith(('.m4a', '.aac', '.mp4', '.mp3')):
            try:
                import librosa
            except ImportError:
                raise RuntimeError("M4A/AAC/MP3 need librosa here: pip install librosa")
            if debug:
                print(f"[USB] libsndfile could not read the file ({sf_error}); decoding with librosa")
            data, sr = librosa.load(filepath, sr=None, mono=False, dtype='float32')
            data = data.reshape(1, -1) if data.ndim == 1 else data
            return _ArraySource(data.T, sr, "decoded via librosa (float32)")
        raise


def usb_stop(timeout=3.0):
    """Stop USB playback (if any) and wait for the playback thread to finish."""
    with _USB_LOCK:
        thread, stop_evt = _USB_CURRENT["thread"], _USB_CURRENT["stop"]
    if stop_evt is not None:
        stop_evt.set()
    if thread is not None and thread.is_alive() and thread is not threading.current_thread():
        thread.join(timeout)


def _usb_playback_thread(source, stream, stop_evt, track_idx, debug):
    block = max(int(USB_DAC_CONFIG.get("usb_buffer_frames", 4096)), 256)
    written = 0
    natural_end = False
    try:
        stream.start()
        last_update = 0.0
        while not stop_evt.is_set():
            data = source.read(block)
            if data is None:
                natural_end = True
                break
            stream.write(data)
            written += len(data)
            now = time.time()
            if now - last_update > 0.25:
                last_update = now
                pos = max(0.0, (written - source.lead_frames) / float(source.samplerate))
                SHARED_STATE.update({'position': min(pos, SHARED_STATE.get('duration') or pos),
                                     'last_update': now})
        if natural_end:
            stream.stop()          # drains: everything already written is played out
        else:
            stream.abort()         # user stop: cut immediately
    except Exception as e:
        print(f"[USB] ✗ Playback error: {e}")
        SHARED_STATE.set('error', f"USB playback error: {e}")
        try:
            stream.abort()
        except Exception:
            pass
    finally:
        try:
            stream.close()
        except Exception:
            pass
        try:
            source.close()
        except Exception:
            pass

    if natural_end and not stop_evt.is_set():
        SHARED_STATE.update({'is_playing': False, 'transport_state': 'STOPPED', 'position': 0})
        if (SHARED_STATE.get('play_all_enabled')
                and SHARED_STATE.get('playback_mode') == PlaybackMode.USB_DIRECT
                and track_idx < SHARED_STATE.get('total_tracks') - 1):
            COMMAND_QUEUE.put(Command(CommandType.PLAY, {'track_idx': track_idx + 1}))
        elif SHARED_STATE.get('play_all_enabled'):
            SHARED_STATE.set('play_all_enabled', False)
    elif not natural_end and not stop_evt.is_set():
        # ended through an error
        SHARED_STATE.update({'is_playing': False, 'transport_state': 'STOPPED'})


# ---------------------------------------------------------------------
# Native DSD over USB (v4.8.1) - Linux/ALSA only
#
# PortAudio has no DSD sample formats, so native DSD talks to libasound
# directly (ctypes, no extra packages). The DAC is opened exclusively as a
# hw: device with one of ALSA's DSD_U* formats - the same thing MPD/Cantata
# does with "dsd_native". The DAC then shows "DSD" instead of "PCM/DoP".
#
# ALSA DSD frame layout: one "sample" holds 8*unit DSD bits per channel
# (unit = 4 for DSD_U32, 2 for DSD_U16, 1 for DSD_U8), the oldest bit in the
# MSB of the oldest byte. ALSA rate = DSD rate / (8*unit), e.g. DSD64 with
# DSD_U32 -> 2822400 / 32 = 88200 Hz.
#   *_BE : bytes in memory in time order (oldest first)
#   *_LE : bytes in memory in reverse order inside each sample
# ---------------------------------------------------------------------

# (format name, bytes per sample per channel, big endian) - preferred first
_ALSA_DSD_FORMATS = (
    ("DSD_U32_BE", 4, True), ("DSD_U32_LE", 4, False),
    ("DSD_U16_BE", 2, True), ("DSD_U16_LE", 2, False),
    ("DSD_U8", 1, True),
)


class _Alsa:
    """Minimal ctypes binding for the few libasound calls we need."""
    _lib = None

    @classmethod
    def lib(cls):
        if cls._lib is not None:
            return cls._lib
        import ctypes, ctypes.util
        name = ctypes.util.find_library('asound')
        if not name:
            raise RuntimeError("libasound not found (native DSD needs ALSA, i.e. Linux)")
        L = ctypes.CDLL(name)
        vp, ci, cu, cl, cul = ctypes.c_void_p, ctypes.c_int, ctypes.c_uint, ctypes.c_long, ctypes.c_ulong
        pvp, pcu, pci = ctypes.POINTER(vp), ctypes.POINTER(cu), ctypes.POINTER(ci)
        sig = {
            'snd_strerror': (ctypes.c_char_p, [ci]),
            'snd_pcm_open': (ci, [pvp, ctypes.c_char_p, ci, ci]),
            'snd_pcm_close': (ci, [vp]),
            'snd_pcm_format_value': (ci, [ctypes.c_char_p]),
            'snd_pcm_hw_params_malloc': (ci, [pvp]),
            'snd_pcm_hw_params_free': (None, [vp]),
            'snd_pcm_hw_params_any': (ci, [vp, vp]),
            'snd_pcm_hw_params_set_access': (ci, [vp, vp, ci]),
            'snd_pcm_hw_params_set_format': (ci, [vp, vp, ci]),
            'snd_pcm_hw_params_set_channels': (ci, [vp, vp, cu]),
            'snd_pcm_hw_params_set_rate': (ci, [vp, vp, cu, ci]),
            'snd_pcm_hw_params_set_buffer_time_near': (ci, [vp, vp, pcu, pci]),
            'snd_pcm_hw_params_set_period_time_near': (ci, [vp, vp, pcu, pci]),
            'snd_pcm_hw_params_get_buffer_size': (ci, [vp, ctypes.POINTER(cul)]),
            'snd_pcm_hw_params_test_format': (ci, [vp, vp, ci]),
            'snd_pcm_format_name': (ctypes.c_char_p, [ci]),
            'snd_pcm_hw_params_get_rate_min': (ci, [vp, pcu, pci]),
            'snd_pcm_hw_params_get_rate_max': (ci, [vp, pcu, pci]),
            'snd_pcm_hw_params_get_channels_min': (ci, [vp, pcu]),
            'snd_pcm_hw_params_get_channels_max': (ci, [vp, pcu]),
            'snd_pcm_hw_params': (ci, [vp, vp]),
            'snd_pcm_sw_params_malloc': (ci, [pvp]),
            'snd_pcm_sw_params_free': (None, [vp]),
            'snd_pcm_sw_params_current': (ci, [vp, vp]),
            'snd_pcm_sw_params_set_start_threshold': (ci, [vp, vp, cul]),
            'snd_pcm_sw_params': (ci, [vp, vp]),
            'snd_pcm_prepare': (ci, [vp]),
            'snd_pcm_writei': (cl, [vp, vp, cul]),
            'snd_pcm_recover': (ci, [vp, ci, ci]),
            'snd_pcm_drain': (ci, [vp]),
            'snd_pcm_drop': (ci, [vp]),
        }
        for fname, (res, args) in sig.items():
            fn = getattr(L, fname)
            fn.restype, fn.argtypes = res, args
        cls._lib = L
        return L

    @classmethod
    def err(cls, code):
        return cls.lib().snd_strerror(code).decode(errors='replace')


def _describe_alsa_params(L, pcm, params):
    """Human-readable summary of what an opened ALSA device offers (formats, channels, rates)."""
    import ctypes
    L.snd_pcm_hw_params_any(pcm, params)
    formats, dsd = [], []
    for fmt in range(0, 64):                      # >= 65 makes some libasound versions abort
        if L.snd_pcm_hw_params_test_format(pcm, params, fmt) == 0:
            nm = L.snd_pcm_format_name(fmt)
            if not nm:
                continue                               # unassigned format id
            nm = nm.decode()
            (dsd if nm.startswith('DSD') else formats).append(nm)
    lo, hi, d = ctypes.c_uint(), ctypes.c_uint(), ctypes.c_int()
    L.snd_pcm_hw_params_get_rate_min(params, ctypes.byref(lo), ctypes.byref(d))
    L.snd_pcm_hw_params_get_rate_max(params, ctypes.byref(hi), ctypes.byref(d))
    clo, chi = ctypes.c_uint(), ctypes.c_uint()
    L.snd_pcm_hw_params_get_channels_min(params, ctypes.byref(clo))
    L.snd_pcm_hw_params_get_channels_max(params, ctypes.byref(chi))
    return (f"PCM formats: {', '.join(formats) or 'none'} | DSD formats: {', '.join(dsd) or 'none'} | "
            f"channels {clo.value}-{chi.value} | rates {lo.value}-{hi.value} Hz")


def probe_alsa_device(device):
    """Print what ALSA device `device` (e.g. 'hw:2,0') offers. Used by --probe-alsa."""
    import ctypes
    L = _Alsa.lib()
    pcm = ctypes.c_void_p()
    rc = L.snd_pcm_open(ctypes.byref(pcm), device.encode(), 0, 0)
    if rc < 0:
        return f"cannot open: {_Alsa.err(rc)}"
    params = ctypes.c_void_p()
    L.snd_pcm_hw_params_malloc(ctypes.byref(params))
    try:
        return _describe_alsa_params(L, pcm, params)
    finally:
        L.snd_pcm_hw_params_free(params)
        L.snd_pcm_close(pcm)


class _AlsaSinkBase:
    """Exclusive ALSA hw: playback with a stream-like interface (start/write/stop/abort/close)
    so the playback thread can use it like a PortAudio stream."""

    def _open_negotiate(self, device, attempts, channels):
        """Open `device` and take the first (format_name, rate_hz) of `attempts` that the
        hardware accepts. Returns the index of the accepted attempt."""
        import ctypes
        L = _Alsa.lib()
        self._L = L
        self._pcm = None
        self.device = device

        pcm = ctypes.c_void_p()
        rc = L.snd_pcm_open(ctypes.byref(pcm), device.encode(), 0, 0)   # PLAYBACK, blocking
        if rc < 0:
            raise RuntimeError(f"cannot open ALSA device '{device}': {_Alsa.err(rc)} "
                               f"(is another program, e.g. PipeWire or MPD, using the DAC?)")
        self._pcm = pcm
        params = ctypes.c_void_p()
        L.snd_pcm_hw_params_malloc(ctypes.byref(params))
        tried, chosen = [], None
        try:
            for idx, (name, rate) in enumerate(attempts):
                fmt = L.snd_pcm_format_value(name.encode())
                if fmt < 0:
                    continue
                L.snd_pcm_hw_params_any(pcm, params)
                step = None
                for label, rc in (
                        ('access', L.snd_pcm_hw_params_set_access(pcm, params, 3)),  # RW_INTERLEAVED
                        ('format', L.snd_pcm_hw_params_set_format(pcm, params, fmt)),
                        ('channels', L.snd_pcm_hw_params_set_channels(pcm, params, channels)),
                        ('rate', L.snd_pcm_hw_params_set_rate(pcm, params, rate, 0))):
                    if rc < 0:
                        step = label
                        break
                if step is None:
                    buf_t, per_t = ctypes.c_uint(500000), ctypes.c_uint(50000)
                    d = ctypes.c_int(0)
                    L.snd_pcm_hw_params_set_buffer_time_near(pcm, params, ctypes.byref(buf_t), ctypes.byref(d))
                    L.snd_pcm_hw_params_set_period_time_near(pcm, params, ctypes.byref(per_t), ctypes.byref(d))
                    rc = L.snd_pcm_hw_params(pcm, params)
                    if rc < 0:
                        step = f"hw_params ({_Alsa.err(rc)})"
                if step is None:
                    size = ctypes.c_ulong(0)
                    L.snd_pcm_hw_params_get_buffer_size(params, ctypes.byref(size))
                    self.buffer_frames = int(size.value)
                    self.format_name, self.samplerate, self.channels = name, rate, channels
                    chosen = idx
                    break
                tried.append(f"{name}@{rate} Hz: {step} refused")
            if chosen is None:
                raise RuntimeError(f"ALSA device '{device}' accepts none of the formats "
                                   f"({'; '.join(tried) or 'no usable format known to libasound'}). "
                                   f"The device reports: {_describe_alsa_params(L, pcm, params)}")
        except Exception:
            L.snd_pcm_hw_params_free(params)
            self.close()
            raise
        L.snd_pcm_hw_params_free(params)

        # start playback once about half of the buffer is filled
        sw = ctypes.c_void_p()
        L.snd_pcm_sw_params_malloc(ctypes.byref(sw))
        L.snd_pcm_sw_params_current(pcm, sw)
        L.snd_pcm_sw_params_set_start_threshold(pcm, sw, max(self.buffer_frames // 2, 1))
        L.snd_pcm_sw_params(pcm, sw)
        L.snd_pcm_sw_params_free(sw)
        L.snd_pcm_prepare(pcm)
        return chosen

    # --- stream-like interface used by the playback thread ---
    def start(self):
        pass                                   # ALSA starts when the start threshold is reached

    def write(self, data):
        data = np.ascontiguousarray(data)
        frames = data.shape[0]
        frame_bytes = data.nbytes // max(frames, 1)
        base, done = data.ctypes.data, 0
        while done < frames:
            n = self._L.snd_pcm_writei(self._pcm, base + done * frame_bytes, frames - done)
            if n < 0:
                rc = self._L.snd_pcm_recover(self._pcm, int(n), 1)    # underrun / suspend
                if rc < 0:
                    raise RuntimeError(f"ALSA write failed: {_Alsa.err(int(n))}")
                continue
            done += int(n)

    def stop(self):
        self._L.snd_pcm_drain(self._pcm)       # play out everything already written

    def abort(self):
        self._L.snd_pcm_drop(self._pcm)        # discard buffered audio immediately

    def close(self):
        if getattr(self, "_pcm", None) is not None:
            self._L.snd_pcm_close(self._pcm)
            self._pcm = None


class _AlsaDsdSink(_AlsaSinkBase):
    """Native DSD output (see the notes above)."""

    def __init__(self, device, dsd_rate, channels=2, formats=None):
        wanted = [f for f in _ALSA_DSD_FORMATS
                  if (formats is None or f[0] in formats) and dsd_rate % (8 * f[1]) == 0]
        attempts = [(name, dsd_rate // (8 * unit)) for name, unit, big in wanted]
        idx = self._open_negotiate(device, attempts, channels)
        self.format_name, self.unit_bytes, self.big_endian = wanted[idx]


# ALSA sample formats for PCM, preferred first, by the number of significant bits in the source
def _pcm_format_order(bits):
    if bits <= 16:
        return ['S16_LE', 'S32_LE', 'S24_3LE', 'S24_LE']
    if bits <= 24:
        return ['S32_LE', 'S24_3LE', 'S24_LE']
    return ['S32_LE']


class _AlsaPcmSink(_AlsaSinkBase):
    """Bit-perfect PCM output on an ALSA hw: device in the file's own sample rate.

    Integer sources (int16 / int32 left-justified) are only re-packed, never scaled or dithered:
    S16_LE as is, S32_LE as is, S24_3LE = upper three bytes, S24_LE = shifted down by 8 bits.
    """

    def __init__(self, device, samplerate, channels, bits, formats=None):
        if sys.byteorder != 'little':
            raise RuntimeError("ALSA PCM backend assumes a little-endian host")
        order = [f for f in _pcm_format_order(bits) if formats is None or f in formats]
        idx = self._open_negotiate(device, [(f, samplerate) for f in order], channels)
        self.format_name = order[idx]

    def write(self, data):
        fmt = self.format_name
        if data.dtype == np.float32:                 # float source: unavoidable conversion, no dither
            wide = np.clip(np.rint(data.astype(np.float64) * 2147483648.0),
                           -2147483648, 2147483647).astype(np.int32)
        elif data.dtype == np.int16:
            if fmt == 'S16_LE':
                return super().write(data)
            wide = data.astype(np.int32) << 16
        else:
            wide = data.astype(np.int32, copy=False)
        if fmt == 'S32_LE':
            out = wide
        elif fmt == 'S24_LE':
            out = wide >> 8                          # arithmetic shift: sign-extended 24-bit
        elif fmt == 'S24_3LE':
            raw = np.ascontiguousarray(wide).astype('<i4', copy=False).view(np.uint8)
            out = raw.reshape(wide.shape[0], wide.shape[1], 4)[:, :, 1:4]
        else:                                        # S16_LE from a wider source (only if bits <= 16)
            out = (wide >> 16).astype(np.int16)
        super().write(out)


class _NativeDsdSource:
    """DSF -> raw DSD frames in the sink's ALSA layout, with a short DSD-silence lead-in/out."""

    def __init__(self, filepath, info, sink):
        self.info = info
        self.unit = sink.unit_bytes
        self.big_endian = sink.big_endian
        self.samplerate = sink.samplerate
        self.channels = info.channels
        self.dtype = sink.format_name
        self.lead_frames = self.samplerate // 10                       # 100 ms
        self.total_frames = -(-info.bytes_per_channel // self.unit)    # music frames
        self.description = f"DSF native DSD via ALSA {sink.format_name} @ {self.samplerate} Hz on {sink.device}"
        self._fp = open(filepath, "rb")
        self._blocks = extract_dsf_blocks(self._fp, info)
        self._buf = np.empty((self.channels, 0), dtype=np.uint8)
        self._lead_left = self.lead_frames
        self._music_left = self.total_frames
        self._tail_left = self.lead_frames

    def _silence(self, frames):
        return np.full((frames, self.channels, self.unit), DOP_SILENCE_BYTE, dtype=np.uint8)

    def read(self, n):
        if self._lead_left:
            m = min(n, self._lead_left); self._lead_left -= m
            return self._silence(m)
        if self._music_left:
            m = min(n, self._music_left); need = m * self.unit
            while self._buf.shape[1] < need:
                try:
                    blk = next(self._blocks)
                except StopIteration:
                    break
                if self.info.lsb_first:
                    blk = _BITREV[blk]                 # DSD needs the oldest bit in the MSB
                self._buf = np.concatenate([self._buf, blk], axis=1)
            if self._buf.shape[1] < need:              # odd tail or truncated file: DSD silence
                pad = np.full((self.channels, need - self._buf.shape[1]), DOP_SILENCE_BYTE, dtype=np.uint8)
                self._buf = np.concatenate([self._buf, pad], axis=1)
            take, self._buf = self._buf[:, :need], self._buf[:, need:]
            self._music_left -= m
            frames = take.reshape(self.channels, m, self.unit).transpose(1, 0, 2)
            if not self.big_endian:
                frames = frames[:, :, ::-1]
            return np.ascontiguousarray(frames)
        if self._tail_left:
            m = min(n, self._tail_left); self._tail_left -= m
            return self._silence(m)
        return None

    def close(self):
        try:
            self._blocks.close()
        finally:
            self._fp.close()


_PROC_ASOUND_CARDS = '/proc/asound/cards'


def _alsa_name_from_portaudio(pa_name):
    """PortAudio's ALSA devices are named like 'iFi (by AMR) Pro iDSD: USB Audio (hw:2,0)'."""
    m = re.search(r'\((hw:\d+,\d+)\)', pa_name or '')
    return m.group(1) if m else None


def _alsa_device_candidates(pa_name):
    """ALSA device names to try for native DSD, best first.

    An explicit USB_DAC_CONFIG['alsa_device'] / --alsa-device wins. Otherwise the card's
    name form 'hw:CARD=<id>,DEV=<n>' (as used in mpd.conf) is tried before the numeric
    'hw:<card>,<dev>', followed by any other card that looks like the same DAC.
    """
    explicit = USB_DAC_CONFIG.get("alsa_device")
    if explicit:
        return [explicit]
    m = re.search(r'\(hw:(\d+),(\d+)\)', pa_name or '')
    dev = m.group(2) if m else '0'
    cards = {}
    try:
        with open(_PROC_ASOUND_CARDS, encoding='utf-8', errors='replace') as f:
            for line in f:
                mm = re.match(r'\s*(\d+)\s+\[([^\]]*?)\s*\]:\s*(.*)', line)
                if mm:
                    cards[int(mm.group(1))] = (mm.group(2), mm.group(3))
    except OSError:
        pass
    cands = []
    if m:
        n = int(m.group(1))
        if n in cards:
            cands.append(f"hw:CARD={cards[n][0]},DEV={dev}")
        cands.append(f"hw:{n},{dev}")
    for n, (cid, desc) in sorted(cards.items()):
        text = f"{cid} {desc}".lower()
        if any(k.lower() in text for k in USB_DAC_CONFIG.get("preferred_names", [])):
            c = f"hw:CARD={cid},DEV={dev}"
            if c not in cands:
                cands.append(c)
    return cands


def _open_native_dsd(filepath, device_info):
    """Returns (source, sink) for native DSD playback or raises with a readable reason."""
    with open(filepath, "rb") as fp:
        info = parse_dsf_info(fp)                      # DSFParseError propagates unchanged
    cands = _alsa_device_candidates(device_info['name'])
    if not cands:
        raise RuntimeError("cannot derive an ALSA device from the PortAudio name; "
                           "use --alsa-device (e.g. 'hw:CARD=iDSD,DEV=0')")
    errors, sink = [], None
    for dev in cands:
        try:
            sink = _AlsaDsdSink(dev, info.dsd_rate, info.channels)
            break
        except Exception as e:
            errors.append(f"[{dev}] {e}")
    if sink is None:
        raise RuntimeError(" || ".join(errors))
    try:
        return _NativeDsdSource(filepath, info, sink), sink
    except Exception:
        sink.close()
        raise


def _open_alsa_pcm(source, device_info):
    """ALSA hw: sink for a PCM/DoP source, trying the same device candidates as native DSD."""
    cands = _alsa_device_candidates(device_info['name'])
    if not cands:
        raise RuntimeError("cannot derive an ALSA device from the PortAudio name; use --alsa-device")
    errors = []
    for dev in cands:
        try:
            return _AlsaPcmSink(dev, source.samplerate, source.channels, source.bits)
        except Exception as e:
            errors.append(f"[{dev}] {e}")
    raise RuntimeError(" || ".join(errors))


def play_audio_usb(filepath, device_idx, debug=False):
    """Start streaming `filepath` to the USB DAC. Returns True once playback has started.

    DSF files: native DSD over ALSA when the DAC offers it (USB_DAC_CONFIG['dsd_mode'] =
    'auto' | 'native' | 'dop'); otherwise DoP. Playback continues in a background thread;
    use usb_stop() to end it.
    """
    usb_stop()
    source, stream = None, None
    try:
        devices = sd.query_devices()
        if device_idx is None or device_idx < 0 or device_idx >= len(devices):
            print(f"[USB] ✗ Device index {device_idx} not available")
            return False
        info = devices[device_idx]
        if debug:
            print(f"[USB] Device: {info['name']}")

        dsd_mode = str(USB_DAC_CONFIG.get("dsd_mode", "auto")).lower()
        if filepath.lower().endswith('.dsf') and dsd_mode in ('auto', 'native'):
            try:
                source, stream = _open_native_dsd(filepath, info)
            except DSFParseError as e:
                print(f"[USB] ✗ {os.path.basename(filepath)}: {e}")
                return False
            except Exception as e:
                print(f"[USB] Native DSD not available: {e}")
                if dsd_mode == 'native':
                    return False
                print("[USB] Falling back to DoP")

        if stream is None:
            source = _open_usb_source(filepath, debug)
            if debug:
                print(f"[USB] Source: {source.description}")
            backend = str(USB_DAC_CONFIG.get("pcm_backend", "auto")).lower()
            if backend in ('auto', 'alsa'):
                try:
                    stream = _open_alsa_pcm(source, info)
                    if debug:
                        print(f"[USB] Output: ALSA direct, {stream.format_name} @ {stream.samplerate} Hz on {stream.device}")
                except Exception as e:
                    if backend == 'alsa':
                        print(f"[USB] ✗ ALSA direct output not available: {e}")
                        source.close()
                        return False
                    if debug:
                        print(f"[USB] ALSA direct output not available ({e}); using PortAudio")
            if stream is None:
                try:
                    sd.check_output_settings(device=device_idx, channels=source.channels,
                                             dtype=source.dtype, samplerate=source.samplerate)
                except Exception as e:
                    print(f"[USB] ✗ Device does not accept {source.samplerate} Hz / {source.channels} ch / "
                          f"{source.dtype} natively: {e}")
                    print("[USB]   (no resampling is done on purpose; use a hw: device and check the DAC's supported rates)")
                    source.close()
                    return False
                stream = sd.OutputStream(
                    samplerate=source.samplerate, device=device_idx, channels=source.channels,
                    dtype=source.dtype, latency='high',
                    blocksize=int(USB_DAC_CONFIG.get("usb_buffer_frames", 4096)),
                    dither_off=True,      # no PortAudio dither
                    clip_off=True,        # no PortAudio clipping/soft-limiting
                )
                if debug:
                    print("[USB] Output: PortAudio")
        elif debug:
            print(f"[USB] Source: {source.description}")
        if debug:
            print(f"[USB] Native rate {source.samplerate} Hz, {source.channels} ch, sample format {source.dtype}")
    except Exception as e:
        print(f"[USB] ✗ Could not start playback: {e}")
        for obj in (stream, source):
            try:
                if obj is not None:
                    obj.close()
            except Exception:
                pass
        return False

    SHARED_STATE.update({
        'position': 0,
        'duration': source.total_frames / float(source.samplerate),
    })
    stop_evt = threading.Event()
    thread = threading.Thread(
        target=_usb_playback_thread,
        args=(source, stream, stop_evt, SHARED_STATE.get('current_track_idx'), debug),
        name="USBPlayer", daemon=True)
    with _USB_LOCK:
        _USB_CURRENT["thread"], _USB_CURRENT["stop"] = thread, stop_evt
    thread.start()
    return True


# =====================================================================
# SECTION 4: DIDL-Lite Metadata Functions (v4.6.1 compatible, v4.6.2 enhanced)
# =====================================================================

def build_didl_with_size(url, title, protocol_info, size=None):
    """Build DIDL-Lite XML metadata"""
    title_escaped = escape(title or "Track")
    size_attr = f' size="{int(size)}"' if isinstance(size, (int, float)) and size > 0 else ''
    didl_open = '<DIDL-Lite xmlns:dc="http://purl.org/dc/elements/1.1/" xmlns:upnp="urn:schemas-upnp-org:metadata-1-0/upnp/" xmlns="urn:schemas-upnp-org:metadata-1-0/DIDL-Lite/">'
    item_open = '<item id="0" parentID="0">'
    title_elem = f'<dc:title>{title_escaped}</dc:title>'
    class_elem = '<upnp:class>object.item.audioItem.musicTrack</upnp:class>'
    res_elem = f'<res protocolInfo="{protocol_info}"{size_attr}>{escape(url)}</res>'
    item_close = '</item>'
    didl_close = '</DIDL-Lite>'
    return f'{didl_open}\n{item_open}\n{title_elem}\n{class_elem}\n{res_elem}\n{item_close}\n{didl_close}'

def minimal_protocol_info(mime):
    """Minimal protocolInfo for DIDL"""
    return f'http-get:*:{mime}:*'

def protocol_info_wav_lpcm(alt_x=False):
    """Full protocolInfo for WAV/LPCM with DLNA flags"""
    mime = 'audio/x-wav' if alt_x else 'audio/wav'
    flags = 'DLNA.ORG_PN=LPCM'
    return mime, f'http-get:*:{mime}:{flags}'

def filesize_bytes_aiff_as_wav(directory, filename):
    """Calculate expected WAV file size for AIFF conversion"""
    try:
        full_path = os.path.join(directory, filename)
        ext = os.path.splitext(filename)[1].lower()
        if ext in ('.aif', '.aiff'):
            with sf.SoundFile(full_path, 'r') as af:
                nch = af.channels
                nf = af.frames
                subtype = (af.subtype or '').upper()
                if 'FLOAT' in subtype:
                    out_sw = 4
                elif '24' in subtype:
                    out_sw = 3
                elif '32' in subtype:
                    out_sw = 4
                else:
                    out_sw = 2
                return 44 + (nf * nch * out_sw)
        else:
            return os.path.getsize(full_path)
    except Exception:
        return None

def filesize_bytes_m4a_as_wav(directory, filename):
    """Calculate expected WAV file size for M4A/AAC conversion"""
    try:
        full_path = os.path.join(directory, filename)
        ext = os.path.splitext(filename)[1].lower()
        if ext in ('.m4a', '.aac', '.mp4'):
            ch, sr, dur = _probe_aac_mp4_via_mutagen(full_path)
            if ch and sr and dur:
                data_bytes = int(dur * sr) * ch * 2
                return 44 + data_bytes
        return os.path.getsize(full_path)
    except Exception:
        return None

# =====================================================================
# SECTION 5: SOAP/UPnP Functions (v4.6.1 + v4.6.2 multi-format logic)
# =====================================================================

def send_soap_request(control_url, soap_body, action, debug=False, timeout=10, retries=3, backoff=0.75):
    """Send SOAP request with retry logic"""
    headers = {
        'Content-Type': 'text/xml; charset="utf-8"',
        'SOAPAction': f'"{action}"',
    }

    for attempt in range(retries):
        try:
            req = urllib.request.Request(control_url, data=soap_body.encode('utf-8'), headers=headers)
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return True, resp.read().decode('utf-8')
        except Exception as e:
            if debug:
                print(f"[SOAP] Attempt {attempt+1}/{retries} failed: {e}")
            if attempt < retries - 1:
                time.sleep(backoff * (attempt + 1))
    
    return False, None

def stop_upnp(control_url, debug=False):
    """Stop UPnP playback"""
    body = '<InstanceID>0</InstanceID>'
    envelope = f'<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" s:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/"><s:Body><u:Stop xmlns:u="urn:schemas-upnp-org:service:AVTransport:1">{body}</u:Stop></s:Body></s:Envelope>'
    action = "urn:schemas-upnp-org:service:AVTransport:1#Stop"
    ok, _ = send_soap_request(control_url, envelope, action, debug=debug, timeout=10, retries=1, backoff=0.5)
    return ok

def pause_upnp(control_url, debug=False):
    """Pause UPnP playback"""
    body = '<InstanceID>0</InstanceID>'
    envelope = f'<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" s:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/"><s:Body><u:Pause xmlns:u="urn:schemas-upnp-org:service:AVTransport:1">{body}</u:Pause></s:Body></s:Envelope>'
    action = "urn:schemas-upnp-org:service:AVTransport:1#Pause"
    ok, _ = send_soap_request(control_url, envelope, action, debug=debug, timeout=10, retries=1, backoff=0.5)
    return ok

def play_upnp(control_url, debug=False):
    """Play UPnP"""
    body = '<InstanceID>0</InstanceID><Speed>1</Speed>'
    soap_body = f'<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" s:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/"><s:Body><u:Play xmlns:u="urn:schemas-upnp-org:service:AVTransport:1">{body}</u:Play></s:Body></s:Envelope>'
    action = "urn:schemas-upnp-org:service:AVTransport:1#Play"
    try:
        ok, _ = send_soap_request(control_url, soap_body, action, debug, timeout=20)
        return ok
    except Exception as e:
        if debug:
            print(f"[SOAP ERROR Play] {e}")
        return False

def get_position_info(control_url, debug=False):
    """Get current position info (Wireshark: called every ~970ms)"""
    body = '<InstanceID>0</InstanceID>'
    envelope = f'<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" s:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/"><s:Body><u:GetPositionInfo xmlns:u="urn:schemas-upnp-org:service:AVTransport:1">{body}</u:GetPositionInfo></s:Body></s:Envelope>'
    action = "urn:schemas-upnp-org:service:AVTransport:1#GetPositionInfo"
    try:
        ok, resp = send_soap_request(control_url, envelope, action, debug, timeout=10)
        if ok and resp:
            try:
                root = ET.fromstring(resp)
                rel_time_elem = root.find('.//RelTime')
                track_duration_elem = root.find('.//TrackDuration')
                rel_time = rel_time_elem.text if rel_time_elem is not None else '0:00:00'
                track_duration = track_duration_elem.text if track_duration_elem is not None else '0:00:00'
                
                def time_to_seconds(time_str):
                    try:
                        parts = time_str.split(':')
                        if len(parts) == 3:
                            h, m, s = parts
                            return int(h) * 3600 + int(m) * 60 + float(s)
                    except:
                        pass
                    return 0
                
                return True, {
                    'position': time_to_seconds(rel_time),
                    'duration': time_to_seconds(track_duration)
                }
            except Exception as e:
                if debug:
                    print(f"[GetPositionInfo] Parse error: {e}")
                return False, None
    except Exception as e:
        if debug:
            print(f"[GetPositionInfo] Error: {e}")
        return False, None

def set_avtransport_uri(control_url, url, metadata, debug=False):
    """Set AVTransport URI with DIDL metadata"""
    body = f'<InstanceID>0</InstanceID><CurrentURI>{escape(url)}</CurrentURI><CurrentURIMetaData>{escape(metadata)}</CurrentURIMetaData>'
    envelope = f'<s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" s:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/"><s:Body><u:SetAVTransportURI xmlns:u="urn:schemas-upnp-org:service:AVTransport:1">{body}</u:SetAVTransportURI></s:Body></s:Envelope>'
    action = "urn:schemas-upnp-org:service:AVTransport:1#SetAVTransportURI"
    ok, _ = send_soap_request(control_url, envelope, action, debug=debug, timeout=30, retries=3, backoff=0.75)
    return ok

def set_avtransport_uri_variants(avtransport_url, url, filename, directory, actual_filename, debug=False):
    """Try multiple DIDL variants for DAC compatibility - v4.7.0 enhanced with DSF/MP4 support"""
    try:
        stop_upnp(avtransport_url, debug=debug)
    except Exception:
        pass

    time.sleep(0.8)

    ext = os.path.splitext(actual_filename)[1].lower()
    
    # Compute content length for virtual WAV resources
    if ext in ('.m4a', '.aac', '.mp4'):
        # Prefer mutagen probe; if unavailable, omit size (renderer may still accept)
        full_path = os.path.join(directory, actual_filename)
        ch, sr, dur = _probe_aac_mp4_via_mutagen(full_path)
        if ch and sr and dur:
            data_bytes = int(dur * sr) * ch * 2
            sz = 44 + data_bytes
        else:
            sz = None
    elif ext in ('.aif', '.aiff'):
        sz = filesize_bytes_aiff_as_wav(directory, actual_filename)
    elif ext == '.dsf':
        sz = filesize_bytes_dsf_as_dop_wav(os.path.join(directory, actual_filename))
    else:
        sz = filesize_bytes_aiff_as_wav(directory, actual_filename)

    format_type = get_format_from_extension(filename)
    
    attempts = []
    
    # For MP3, M4A, FLAC, DSF: use format-specific variants (v4.6.2 ENHANCED)
    if format_type in ('mp3', 'm4a', 'flac', 'dsf'):
        filesize = get_file_size(os.path.join(directory, actual_filename))
        metadata_dict = extract_metadata(os.path.join(directory, actual_filename)) if AUDIO_FORMAT_CONFIG.get(format_type, {}).get('requires_metadata_extraction', False) else None
        
        # Add format-specific DIDL variants
        protocol_variants = AUDIO_FORMAT_CONFIG.get(format_type, {}).get('protocol_info_variants', [])
        for idx, proto in enumerate(protocol_variants):
            title = filename
            didl = build_didl_with_size(url, title, proto, filesize)
            attempts.append((f'didl_{format_type}_v{idx}', didl))
    
    # For WAV/AIFF: use original logic (unchanged from v4.6.1)
    elif ext in ('.wav', '.aif', '.aiff'):
        attempts.append(('didl_min_wav', build_didl_with_size(url, filename, minimal_protocol_info('audio/wav'), sz)))
        attempts.append(('didl_min_xwav', build_didl_with_size(url, filename, minimal_protocol_info('audio/x-wav'), sz)))
        pi_wav = protocol_info_wav_lpcm(alt_x=False)
        pi_xwav = protocol_info_wav_lpcm(alt_x=True)
        attempts.append(('didl_lpcm_wav', build_didl_with_size(url, filename, pi_wav[1], sz)))
        attempts.append(('didl_lpcm_xwav', build_didl_with_size(url, filename, pi_xwav[1], sz)))
    else:
        base_mime = 'audio/mpeg' if ext == '.mp3' else 'application/octet-stream'
        attempts.append(('didl_min_generic', build_didl_with_size(url, filename, minimal_protocol_info(base_mime), sz)))

    # NOW try all attempts
    for i, (label, meta) in enumerate(attempts, 1):
        if debug:
            print(f"[SetAVTransportURI] Attempt {i}/{len(attempts)}: {label} (format={format_type})")
        
        ok = set_avtransport_uri(avtransport_url, url, meta, debug=debug)
        if ok:
            if debug:
                print(f"[SetAVTransportURI] ✓ Success with variant: {label}")
            return True
        
        time.sleep(1.0)

    return False

# =====================================================================
# SECTION 6: Polling Thread (v4.6.1, unchanged)
# =====================================================================

class PollingThread(threading.Thread):
    """Polls GetPositionInfo every 970ms with auto-next detection"""

    def __init__(self, control_url, interval_ms=970, debug=False):
        super().__init__(daemon=True)
        self.control_url = control_url
        self.interval = interval_ms / 1000.0
        self.running = True
        self.debug = debug
        self.paused = False

    def run(self):
        """Polling thread (970ms interval) - ONLY for UPnP mode"""
        while self.running:
            try:
                playback_mode = SHARED_STATE.get('playback_mode')
                
                # CRITICAL: Only poll if UPnP mode
                if not self.control_url or playback_mode == PlaybackMode.USB_DIRECT:
                    # USB mode - no polling needed
                    time.sleep(0.97)
                    continue
            except Exception:
                pass
            try:
                start = time.time()
                ok, position_info = get_position_info(self.control_url, debug=self.debug)

                if ok and position_info:
                    pos = position_info['position']
                    dur = position_info['duration']

                    SHARED_STATE.update({
                        'position': pos,
                        'duration': dur,
                        'last_update': time.time()
                    })

                    if SHARED_STATE.get('play_all_enabled'):
                        track_started = SHARED_STATE.get('track_started')
                        track_start_time = SHARED_STATE.get('track_start_time')
                        last_pos = SHARED_STATE.get('last_position')

                        if not track_started and pos > 2.0:
                            SHARED_STATE.update({
                                'track_started': True,
                                'track_start_time': time.time()
                            })
                            if self.debug:
                                print(f"[Poll] Track started playing (pos={pos:.1f}s)")

                        if track_started:
                            time_since_start = time.time() - track_start_time

                            if time_since_start > 3.0:
                                track_ended = False

                                if last_pos > 5 and pos < 3 and dur > 0:
                                    track_ended = True
                                    if self.debug:
                                        print(f"[Poll] Track ended (position reset: {last_pos:.1f}s -> {pos:.1f}s)")

                                elif dur > 0 and pos >= dur - 2:
                                    track_ended = True
                                    if self.debug:
                                        print(f"[Poll] Track ended (near end: {pos:.1f}s / {dur:.1f}s)")

                                if track_ended:
                                    current_idx = SHARED_STATE.get('current_track_idx')
                                    total_tracks = SHARED_STATE.get('total_tracks')

                                    if current_idx < total_tracks - 1:
                                        if self.debug:
                                            print(f"[Poll] Auto-next to track {current_idx + 2}")
                                        SHARED_STATE.set('track_started', False)
                                        COMMAND_QUEUE.put(Command(CommandType.NEXT))
                                    else:
                                        SHARED_STATE.set('play_all_enabled', False)
                                        if self.debug:
                                            print(f"[Poll] Play All finished")

                    SHARED_STATE.set('last_position', pos)

                elapsed = time.time() - start
                remaining = self.interval - elapsed

                if remaining > 0:
                    time.sleep(remaining)
                else:
                    if self.debug:
                        print(f"[Poll] Warning: SOAP call took {elapsed:.1f}s")

            except Exception as e:
                if self.debug:
                    print(f"[Poll] Error: {e}")
                time.sleep(self.interval)

    def pause_polling(self):
        self.paused = True

    def resume_polling(self):
        self.paused = False

    def stop(self):
        self.running = False

# =====================================================================
# SECTION 7: Command Worker Thread (v4.6.1 + v4.6.2 format awareness + USB)
# =====================================================================

class CommandWorkerThread(threading.Thread):
    """Processes user commands from queue"""

    def __init__(self, control_url, files, directory, advertise_host, port, debug=False):
        super().__init__(daemon=True)
        self.control_url = control_url
        self.files = files
        self.directory = directory
        self.advertise_host = advertise_host
        self.port = port
        self.debug = debug
        self.running = True

    def run(self):
        """Main command processing loop"""
        while self.running:
            try:
                cmd = COMMAND_QUEUE.get(timeout=0.1)
                
                if cmd.type == CommandType.PLAY:
                    self._handle_play(cmd)
                elif cmd.type == CommandType.PAUSE:
                    self._handle_pause(cmd)
                elif cmd.type == CommandType.STOP:
                    self._handle_stop(cmd)
                elif cmd.type == CommandType.NEXT:
                    self._handle_next(cmd)
                elif cmd.type == CommandType.PREVIOUS:
                    self._handle_previous(cmd)
                elif cmd.type == CommandType.SET_TRACK:
                    self._handle_set_track(cmd)
                elif cmd.type == CommandType.QUIT:
                    break

            except Empty:
                continue
            except Exception as e:
                if self.debug:
                    print(f"[CommandWorker] Error: {e}")
                SHARED_STATE.set('error', str(e))

    def _handle_play(self, cmd):
        """Handle play command with format-aware metadata"""
        
        track_idx = cmd.args.get('track_idx', SHARED_STATE.get('current_track_idx'))
        
        if track_idx < 0 or track_idx >= len(self.files):
            print(f"[CommandWorker] Invalid track index: {track_idx}")
            return
        
        filename = self.files[track_idx]
        fullpath = os.path.join(self.directory, filename)
        format_type = get_format_from_extension(filename)
        
        ext = os.path.splitext(filename)[1].lower()
        
        if format_type is None:
            print(f"[CommandWorker] Unsupported format: {filename}")
            SHARED_STATE.set('error', f"Unsupported format: {filename}")
            return
        
        SHARED_STATE.update({
            'current_track_idx': track_idx,
            'current_track_name': filename,
            'is_playing': True,
            'transport_state': 'TRANSITIONING',
            'track_started': False,
            'track_start_time': 0,
            'last_position': 0
        })
        
        playback_mode = SHARED_STATE.get('playback_mode')
        
        if playback_mode == PlaybackMode.USB_DIRECT:
            usb_device_idx = SHARED_STATE.get('usb_device_index')
            
            if self.debug:
                print(f"[CommandWorker] USB playback: {filename} on device {usb_device_idx}")
            
            # Playback runs in its own thread (v4.8.0), so this returns right after start
            success = play_audio_usb(fullpath, usb_device_idx, self.debug)
            
            if success:
                fmt = format_type.upper() if format_type else '?'
                SHARED_STATE.set('transport_state', 'PLAYING')
                print(f"[CommandWorker] ▶ Playing (USB): {filename} [{fmt}]")
            else:
                SHARED_STATE.update({
                    'is_playing': False,
                    'transport_state': 'STOPPED',
                    'error': 'USB playback failed'
                })
                print(f"[CommandWorker] ✗ USB playback failed: {filename}")
            
            return  # CRITICAL: Don't run UPnP code!
        
        # UPnP Network Playback (existing logic + NEW MP4/DSF support)
        if ext in ('.aif', '.aiff', '.m4a', '.aac', '.mp4', '.dsf'):
            wav_name = os.path.splitext(filename)[0] + '.wav'
            file_url = f"http://{self.advertise_host}:{self.port}/{urllib.parse.quote(wav_name)}"
        else:
            file_url = f"http://{self.advertise_host}:{self.port}/{urllib.parse.quote(filename)}"

        stop_upnp(self.control_url, debug=self.debug)
        time.sleep(0.3)

        ok = set_avtransport_uri_variants(
            self.control_url,
            file_url,
            wav_name if ext in ('.aif', '.aiff', '.m4a', '.aac', '.mp4', '.dsf') else filename,
            self.directory,
            filename,
            debug=self.debug
        )

        if not ok:
            print(f"[CommandWorker] SetAVTransportURI failed (all variants)")
            SHARED_STATE.update({'is_playing': False, 'error': 'SetAVTransportURI failed'})
            return

        time.sleep(0.3)

        ok = play_upnp(self.control_url, debug=self.debug)
        if ok:
            SHARED_STATE.set('transport_state', 'PLAYING')
            fmt = format_type.upper() if format_type else "?"
            print(f"[CommandWorker] ✓ Playing: {filename} [{fmt}]")
        else:
            SHARED_STATE.update({'is_playing': False, 'error': 'Play failed'})
            print(f"[CommandWorker] ✗ Play failed")

    def _handle_pause(self, cmd):
        playback_mode = SHARED_STATE.get('playback_mode')
        
        if playback_mode == PlaybackMode.USB_DIRECT:
            SHARED_STATE.update({'is_playing': False, 'transport_state': 'PAUSED'})
            usb_stop()
            print(f"[CommandWorker] ✓ Paused (USB)")
        else:
            ok = pause_upnp(self.control_url, debug=self.debug)
            if ok:
                SHARED_STATE.update({'is_playing': False, 'transport_state': 'PAUSED'})
                print(f"[CommandWorker] ✓ Paused")
            else:
                print(f"[CommandWorker] ✗ Pause failed")

    def _handle_next(self, cmd):
        """Handle next track command (works for both USB and UPnP)"""
        playback_mode = SHARED_STATE.get('playback_mode')
        current_idx = SHARED_STATE.get('current_track_idx')
        
        if current_idx >= len(self.files) - 1:
            print("[CommandWorker] Already at last track")
            return
        
        if playback_mode == PlaybackMode.USB_DIRECT:
            try:
                usb_stop()
            except:
                pass
            
            next_idx = current_idx + 1
            self._handle_play(Command(CommandType.PLAY, {'track_idx': next_idx}))
        else:
            stop_upnp(self.control_url, debug=self.debug)
            time.sleep(0.3)
            
            next_idx = current_idx + 1
            self._handle_play(Command(CommandType.PLAY, {'track_idx': next_idx}))

    def _handle_previous(self, cmd):
        """Handle previous track command (works for both USB and UPnP)"""
        playback_mode = SHARED_STATE.get('playback_mode')
        current_idx = SHARED_STATE.get('current_track_idx')
        
        if current_idx <= 0:
            print("[CommandWorker] Already at first track")
            return
        
        if playback_mode == PlaybackMode.USB_DIRECT:
            try:
                usb_stop()
            except:
                pass
            
            prev_idx = current_idx - 1
            self._handle_play(Command(CommandType.PLAY, {'track_idx': prev_idx}))
        else:
            stop_upnp(self.control_url, debug=self.debug)
            time.sleep(0.3)
            
            prev_idx = current_idx - 1
            self._handle_play(Command(CommandType.PLAY, {'track_idx': prev_idx}))

    def _handle_stop(self, cmd):
        """Stop playback (works for both USB and UPnP)"""
        playback_mode = SHARED_STATE.get('playback_mode')
        
        if playback_mode == PlaybackMode.USB_DIRECT:
            try:
                usb_stop()
            except:
                pass
            
            SHARED_STATE.update({
                'is_playing': False,
                'transport_state': 'STOPPED'
            })
            print("[CommandWorker] ✓ Stopped")
        else:
            ok = pause_upnp(self.control_url, debug=self.debug)
            time.sleep(0.2)
            ok = stop_upnp(self.control_url, debug=self.debug)
            
            if ok:
                SHARED_STATE.update({
                    'is_playing': False,
                    'transport_state': 'STOPPED'
                })
                print("[CommandWorker] ✓ Stopped")
            else:
                print("[CommandWorker] ✗ Stop failed")

    def _handle_set_track(self, cmd):
        """Set track and play it"""
        track_idx = cmd.args.get('track_idx', 0)
        self._handle_play(Command(CommandType.PLAY, {'track_idx': track_idx}))

    def stop(self):
        self.running = False

# =====================================================================
# SECTION 8: HTTP Server (v4.7.0 - ENHANCED with AAC/MP4/DSF streaming)
# =====================================================================

BASE_DIR = "."

def ensure_mime_types():
    """Register MIME types for all supported audio formats (v4.7.0 enhanced)"""
    mimetypes.add_type('audio/wav', '.wav')
    mimetypes.add_type('audio/x-wav', '.x-wav')
    mimetypes.add_type('audio/flac', '.flac')
    mimetypes.add_type('audio/aac', '.aac')
    mimetypes.add_type('audio/mpeg', '.mp3')
    mimetypes.add_type('audio/mp3', '.mp3')
    mimetypes.add_type('audio/m4a', '.m4a')
    mimetypes.add_type('audio/mp4', '.mp4')
    mimetypes.add_type('audio/ogg', '.ogg')
    mimetypes.add_type('audio/vnd.sony.dsf', '.dsf')

class StaticAudioHandler(http.server.SimpleHTTPRequestHandler):
    """HTTP handler with multi-format support and chunked streaming (v4.7.0 enhanced)"""

    def do_GET(self):
        """GET handler with base_dir-aware file serving + AAC/MP4/DSF → WAV conversion"""
        from urllib.parse import unquote
        base_dir = self.server.base_dir

        path = unquote(self.path[1:])
        fullpath = os.path.join(base_dir, path)
        
        if hasattr(self.server, 'debug') and self.server.debug:
            print(f"[HTTP] GET request: /{path}")
            print(f"[HTTP] Full path: {fullpath}")
            print(f"[HTTP] Exists: {os.path.exists(fullpath)}")
        
        # Check if file exists in base_dir
        if not os.path.exists(fullpath):
            # === AAC/M4A/MP4 → WAV (faad2, no ffmpeg, no CoreAudio) ===
            if path.lower().endswith('.wav'):
                possible_m4a = fullpath[:-4] + '.m4a'
                possible_aac = fullpath[:-4] + '.aac'
                possible_mp4 = fullpath[:-4] + '.mp4'
                for candidate in [possible_m4a, possible_aac, possible_mp4]:
                    if os.path.exists(candidate):
                        try:
                            return stream_aac_mp4_as_wav_via_faad(self, candidate)
                        except BrokenPipeError:
                            return
                        except Exception as e:
                            if hasattr(self.server, 'debug') and self.server.debug:
                                print(f"[HTTP] AAC/MP4 streaming error: {e}")
                            try:
                                self.send_error(500)
                            except:
                                pass
                            return
            
            # === DSF → DoP WAV (24-bit @ 176.4/352.8 kHz), no DSF header ===
            if path.lower().endswith('.wav'):
                possible_dsf = fullpath[:-4] + '.dsf'
                if os.path.exists(possible_dsf):
                    try:
                        total_len = filesize_bytes_dsf_as_dop_wav(possible_dsf)
                        gen = dsf_to_dop_pcm_chunks(possible_dsf)
                        first_chunk, dop_rate, total_payload_bytes = next(gen)
                        wav_header = _build_wav_header(2, dop_rate, 24, total_payload_bytes)

                        self.send_response(200)
                        self.send_header('Content-Type', 'audio/wav')
                        self.send_header('Content-Length', str(44 + total_payload_bytes))
                        self.send_header('Accept-Ranges', 'bytes')
                        self.end_headers()

                        self.wfile.write(wav_header)
                        self.wfile.write(first_chunk)
                        self.wfile.flush()

                        for chunk, _, _ in gen:
                            self.wfile.write(chunk)
                            self.wfile.flush()
                        return
                    except StopIteration:
                        self.send_error(416)
                        return
                    except (BrokenPipeError, ConnectionResetError):
                        return
                    except Exception as e:
                        if hasattr(self.server, 'debug') and self.server.debug:
                            print(f"[HTTP] DSF→DoP error: {e}")
                        try:
                            self.send_error(500)
                        except:
                            pass
                        return
            
            # Try AIFF fallback for .wav requests
            if path.lower().endswith('.wav'):
                possible_aiff = fullpath[:-4] + '.aiff'
                possible_aif = fullpath[:-4] + '.aif'
                
                for candidate in [possible_aiff, possible_aif]:
                    if os.path.exists(candidate):
                        try:
                            info = sf.info(candidate)
                            samplerate = info.samplerate
                            nch = info.channels
                            nframes = info.frames
                            sampwidth = 2
                            datasize = nframes * nch * sampwidth
                            totalsize = 44 + datasize
                            
                            header = self._wav_header_bytes(nch, sampwidth, samplerate, nframes)
                            
                            self.send_response(200)
                            self.send_header('Content-Type', 'audio/wav')
                            self.send_header('Content-Length', str(totalsize))
                            self.send_header('Accept-Ranges', 'bytes')
                            self.end_headers()
                            
                            self.wfile.write(header)
                            
                            CHUNKSIZE = 65536
                            with sf.SoundFile(candidate, 'r') as f:
                                while True:
                                    try:
                                        data = f.read(CHUNKSIZE, dtype='int16')
                                        if data.size == 0:
                                            break
                                        self.wfile.write(data.tobytes())
                                        self.wfile.flush()
                                    except (BrokenPipeError, ConnectionResetError):
                                        if hasattr(self.server, 'debug') and self.server.debug:
                                            print(f"[HTTP] Client disconnected")
                                        break
                                    except Exception as e:
                                        if hasattr(self.server, 'debug') and self.server.debug:
                                            print(f"[HTTP] Streaming error: {e}")
                                        break
                            
                            if hasattr(self.server, 'debug') and self.server.debug:
                                print(f"[HTTP] ✓ Streamed AIFF→WAV")
                            return
                        except BrokenPipeError:
                            return
                        except Exception as e:
                            print(f"[HTTP] Error: {e}")
                            try:
                                self.send_error(500)
                            except:
                                pass
                            return
            
            if hasattr(self.server, 'debug') and self.server.debug:
                print(f"[HTTP] ✗ 404: {fullpath}")
            self.send_error(404)
            return
        
        # FILE EXISTS
        if hasattr(self.server, 'debug') and self.server.debug:
            print(f"[HTTP] ✓ Found: {fullpath}")
        
        try:
            stat_info = os.stat(fullpath)
            size = stat_info.st_size
            
            self.send_response(200)
            
            mime_type, _ = mimetypes.guess_type(fullpath)
            if mime_type is None:
                mime_type = 'application/octet-stream'
            
            self.send_header('Content-Type', mime_type)
            self.send_header('Content-Length', str(size))
            self.send_header('Accept-Ranges', 'bytes')
            self.end_headers()
            
            with open(fullpath, 'rb') as f:
                self.wfile.write(f.read())

        except Exception as e:
            if hasattr(self.server, 'debug') and self.server.debug:
                print(f"[HTTP] Error serving {fullpath}: {e}")
            try:
                self.send_error(500)
            except:
                pass

    def _wav_header_bytes(self, nch, sampwidth, framerate, nframes):
        datasize = nframes * nch * sampwidth
        header = struct.pack(
            "<4sI4s4sIHHIIHH4sI",
            b"RIFF",
            36 + datasize,
            b"WAVE",
            b"fmt ",
            16,
            1,
            nch,
            framerate,
            framerate * nch * sampwidth,
            nch * sampwidth,
            sampwidth * 8,
            b"data",
            datasize,
        )
        return header

    def log_message(self, format, *args):
        if hasattr(self.server, 'debug') and self.server.debug:
            super().log_message(format, *args)

class ThreadedHTTPServer(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True

def start_http_server(directory, host, port, debug=False):
    httpd = ThreadedHTTPServer((host, port), StaticAudioHandler)
    httpd.debug = debug
    httpd.base_dir = os.path.abspath(directory)
    
    t = threading.Thread(target=httpd.serve_forever, daemon=True)
    t.start()
    
    print(f"[HTTP] Serving {directory} on {host}:{port}")
    print(f"[HTTP] BASE_DIR: {httpd.base_dir}")
    
    return httpd

# =====================================================================
# SECTION 9: UPnP Discovery (v4.6.1, unchanged)
# =====================================================================

def discover_upnp_devices(service_type, timeout=5, debug=False):
    MSEARCH = (
        'M-SEARCH * HTTP/1.1\r\n'
        'HOST:239.255.255.250:1900\r\n'
        'MAN:"ssdp:discover"\r\n'
        f'ST:{service_type}\r\n'
        'MX:1\r\n\r\n'
    )

    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
    sock.settimeout(timeout)
    devices = []

    try:
        sock.sendto(MSEARCH.encode('utf-8'), ('239.255.255.250', 1900))
        start_time = time.time()

        while True:
            try:
                data, addr = sock.recvfrom(65507)
                text = data.decode('utf-8', errors='replace')
                location = None

                for line in text.split("\r\n"):
                    if line.lower().startswith("location:"):
                        location = line.split(":", 1)[1].strip()

                if location and location not in devices:
                    devices.append(location)

            except socket.timeout:
                break

            if time.time() - start_time > timeout:
                break

    finally:
        try:
            sock.close()
        except Exception:
            pass

    return devices

def get_service_urls(description_url, debug=False):
    try:
        with urllib.request.urlopen(description_url, timeout=10) as resp:
            xml_data = resp.read()
        root = ET.fromstring(xml_data)
    except Exception:
        return None, None

    ns = {"urn": "urn:schemas-upnp-org:device-1-0"}

    avtransport_url = None
    connectionmgr_url = None

    for service in root.findall(".//urn:service", ns):
        st = service.find("urn:serviceType", ns)
        cu = service.find("urn:controlURL", ns)

        if st is None or cu is None:
            continue

        service_type = (st.text or "")
        control_url = (cu.text or "")

        base = description_url.rsplit("/", 1)[0]
        full_url = urljoin(base + "/", control_url)

        if "AVTransport" in service_type:
            avtransport_url = full_url
        elif "ConnectionManager" in service_type:
            connectionmgr_url = full_url

    return avtransport_url, connectionmgr_url

def get_lan_advertise_ip(fallback='127.0.0.1'):
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except Exception:
        return fallback

# =====================================================================
# SECTION 9.5: Audio File Listing (FIXED - with proper track sorting)
# =====================================================================

def extract_track_number(filepath, debug=False):
    """Extract track number from audio file metadata or filename"""
    import re
    basename = os.path.basename(filepath)
    
    # Method 1: Try metadata (mutagen)
    if MUTAGEN_SUPPORT:
        try:  
            audio = mutagen.File(filepath, easy=True)
            if audio:  
                for tag_key in ['tracknumber', 'TRCK', 'TRK']: 
                    tags = audio.get(tag_key)
                    if tags:
                        track_str = str(tags[0]).split('/')[0].strip()
                        try:
                            num = int(track_str)
                            if debug:
                                print(f"[TRACK-META] {basename} -> #{num}")
                            return num
                        except (ValueError, IndexError):
                            pass
        except Exception:  
            pass
    
    # Method 2: Parse filename
    match = re.match(r'^(\d{1,3})\s*[\-_.:\s\.]', basename)
    if match:
        try:
            num = int(match.group(1))
            if debug:
                print(f"[TRACK-FILE] {basename} -> #{num}")
            return num
        except ValueError:
            pass
    
    if debug:
        print(f"[TRACK-NONE] {basename} -> NO TRACK NUMBER")
    return None

def list_audio_files(directory, debug=False):
    """List audio files sorted by track number (v4.7.0 supports DSF)"""
    supported_exts = {'.wav', '.aiff', '.aif', '.flac', '.mp3', '.m4a', '.aac', '.mp4', '.dsf'}
    
    entries = []
    
    try:
        for filename in os.listdir(directory):
            if filename.startswith('.'):
                continue
            
            ext = os.path.splitext(filename)[1].lower()
            if ext not in supported_exts:
                continue
            
            filepath = os.path.join(directory, filename)
            track_num = extract_track_number(filepath, debug=debug)
            
            if track_num is not None:  
                sort_key = (0, track_num, filename)
            else:
                sort_key = (1, 99999, filename)
            
            entries.append((filename, sort_key))
    
    except Exception as e: 
        print(f"[ERROR] list_audio_files: {e}")
        return []
    
    entries.sort(key=lambda x: x[1])
    sorted_files = [filename for filename, _ in entries]
    
    if debug:
        print(f"\n[LIST-AUDIO] Sorted {len(sorted_files)} files:\n")
        for i, f in enumerate(sorted_files, 1):
            tn = extract_track_number(os.path.join(directory, f), debug=False)
            tn_str = f"#{tn: 2d}" if tn is not None else "? ?"
            print(f"  {i:2d}.  {tn_str}  {f}")
        print()
    
    return sorted_files

# =====================================================================
# SECTION 10: Interactive UI (v4.6.1 + v4.6.2 format display + USB mode switching)
# =====================================================================

def interactive_ui(files, polling_thread, command_worker, debug=False):
    print(f"\n{'='*80}")
    print("ULTIMATE HIFI AUDIO PLAYER v4.8.5 - Multi-Format + USB + AAC/MP4/DSF Support")
    print(f"{'='*80}")
    print("Threading:  Command Queue + 970ms Polling (Wireshark-validated)")
    print("Formats: WAV, AIFF, MP3, FLAC, AAC, M4A, MP4, DSF")
    print("Modes: UPnP Network + USB Direct")
    if USB_DEVICES_QUERYABLE:
        print("✓ USB Detection Available")
    else:
        print("✗ USB Detection Not Available")
    print(f"{'='*80}\n")

    SHARED_STATE.set('total_tracks', len(files))

    while True:
        state = SHARED_STATE.get_all()
        playback_mode = state.get('playback_mode', PlaybackMode.UPNP_NETWORK)

        print(f"\n{'='*80}")
        print("AVAILABLE TRACKS (Album Order)")
        print(f"{'='*80}")

        for i, f in enumerate(files):
            is_current = (i == state['current_track_idx'] and state['is_playing'])
            prefix = "▶" if is_current else " "
            
            fmt = get_format_from_extension(f).upper() if get_format_from_extension(f) else "?"
            print(f"{prefix} {i+1:2d}. {f:<50} [{fmt}]")

        print(f"\n{'='*80}")
        print("STATUS")
        print(f"{'='*80}")

        mode_name = "USB Direct" if playback_mode == PlaybackMode.USB_DIRECT else "UPnP Network"
        print(f"Mode: {mode_name}")

        if playback_mode == PlaybackMode.USB_DIRECT and state.get('usb_device_name'):
            print(f"Device: {state['usb_device_name']}")

        if state['is_playing']:
            if playback_mode == PlaybackMode.USB_DIRECT:
                print(f"▶ Playing: {state['current_track_name']} (USB Direct)")
            else:
                pos = state['position']
                dur = state['duration']
                print(f"▶ Playing:  {state['current_track_name']}")

                if state['play_all_enabled']:
                    start_idx = state['play_all_start_idx']
                    print(f" Mode: Sequential (Play All from track {start_idx+1})")
                else:
                    print(f" Mode: Single Track")

                print(f" Position:  {int(pos//60)}:{int(pos%60):02d} / {int(dur//60)}:{int(dur%60):02d}")
        else:
            print(f"⸸ State: {state['transport_state']}")

        if state['error']: 
            print(f"✗ Error: {state['error']}")
            SHARED_STATE.set('error', None)

        print(f"\n{'='*80}")
        print("COMMANDS")
        print(f"{'='*80}")
        print(f"1-{len(files)}: Play single track")
        print(f"a:  Play All from track (sequential)")
        print(f"p: Play/Resume | s: Stop | n: Next | b: Previous")
        if USB_DEVICES_QUERYABLE: 
            print(f"m: Toggle Mode (USB ↔ UPnP)")
            print(f"d: Select USB Device")
        print(f"q: Quit")
        print(f"{'='*80}")

        choice = input("\nCommand: ").strip().lower()

        if choice == 'q':
            SHARED_STATE.set('play_all_enabled', False)
            COMMAND_QUEUE.put(Command(CommandType.STOP))
            if state['is_playing']:
                print("\n[Quit] Stopping playback before exit...")
                SHARED_STATE.set('play_all_enabled', False)
                COMMAND_QUEUE.put(Command(CommandType.STOP))
                
                timeout = 5
                start = time.time()
                while (SHARED_STATE.get('transport_state') != 'STOPPED' and 
                       (time.time() - start) < timeout):
                    time.sleep(0.1)
                
                if SHARED_STATE.get('is_playing'):
                    print("[Quit] Warning: Playback did not stop in time, continuing shutdown...")
                else:
                    print("[Quit] Playback stopped successfully")

            COMMAND_QUEUE.put(Command(CommandType.QUIT))
            break

        elif choice == 'm' and USB_DEVICES_QUERYABLE:
            current_mode = SHARED_STATE.get('playback_mode')
            new_mode = PlaybackMode.USB_DIRECT if current_mode == PlaybackMode.UPNP_NETWORK else PlaybackMode.UPNP_NETWORK
            SHARED_STATE.set('playback_mode', new_mode)
            mode_name = "USB Direct" if new_mode == PlaybackMode.USB_DIRECT else "UPnP Network"
            print(f"✓ Switched to {mode_name} mode")
            
            if new_mode == PlaybackMode.USB_DIRECT:
                polling_thread.pause_polling()
            else:
                polling_thread.resume_polling()

        elif choice == 'd' and USB_DEVICES_QUERYABLE:
            dacs = list_usb_dacs(debug=debug)
            
            print(f"\n{'='*80}")
            print("AVAILABLE USB DEVICES")
            print(f"{'='*80}")
            
            for dac in dacs:
                print(f"[{dac['index']}] {dac['name']}")
                print(f"    {dac['channels']}ch @ {dac['sample_rate']}Hz ({dac['hostapi']})")
            
            sel = input("\nSelect device index (or Enter for auto): ").strip()
            if sel.isdigit():
                idx = int(sel)
                if any(d['index'] == idx for d in dacs):
                    selected_dac = next(d for d in dacs if d['index'] == idx)
                    SHARED_STATE.update({
                        'usb_device_index': idx,
                        'usb_device_name': selected_dac['name']
                    })
                    print(f"✓ Selected:  {selected_dac['name']}")
                else:
                    print("✗ Invalid device index")
            else:
                idx, device = find_dac(debug=debug)
                if idx is not None:
                    SHARED_STATE.update({
                        'usb_device_index': idx,
                        'usb_device_name': device['name']
                    })
                    print(f"✓ Auto-detected: {device['name']}")
                else:
                    print("✗ No compatible device found")

        elif choice == 'a':
            try:
                start_track = input(f"Start from track (1-{len(files)}, default=1): ").strip()
                start_idx = int(start_track) - 1 if start_track else 0
                if 0 <= start_idx < len(files):
                    SHARED_STATE.update({
                        'play_all_enabled': True,
                        'play_all_start_idx': start_idx,
                        'last_position': 0,
                        'track_started': False,
                        'track_start_time': 0
                    })
                    COMMAND_QUEUE.put(Command(CommandType.PLAY, {'track_idx': start_idx}))
                    print(f"▶ Starting Play All from track {start_idx+1}")
                else:
                    print("Invalid track number")
            except ValueError: 
                print("Invalid input")

        elif choice == 'p':
            current_idx = state['current_track_idx']
            COMMAND_QUEUE.put(Command(CommandType.PLAY, {'track_idx': current_idx}))

        elif choice == 'n':
            playback_mode = state.get('playback_mode', PlaybackMode.UPNP_NETWORK)
            if state['current_track_idx'] < len(files) - 1:
                COMMAND_QUEUE.put(Command(CommandType.NEXT))
                if playback_mode == PlaybackMode.USB_DIRECT:
                    print(f"▶ Next:  {files[state['current_track_idx'] + 1]}")
                else:
                    print("▶ Next")
            else:
                print("Already at last track")
        
        elif choice == 'b':
            playback_mode = state.get('playback_mode', PlaybackMode.UPNP_NETWORK)
            if state['current_track_idx'] > 0:
                COMMAND_QUEUE.put(Command(CommandType.PREVIOUS))
                if playback_mode == PlaybackMode.USB_DIRECT:
                    print(f"▶ Previous: {files[state['current_track_idx'] - 1]}")
                else:
                    print("▶ Previous")
            else:
                print("Already at first track")
        
        elif choice == 's':
            SHARED_STATE.set('play_all_enabled', False)
            COMMAND_QUEUE.put(Command(CommandType.STOP))
            print("⏹ Stopping")

        else:
            try:
                sel = int(choice)
                if 1 <= sel <= len(files):
                    SHARED_STATE.set('play_all_enabled', False)
                    COMMAND_QUEUE.put(Command(CommandType.SET_TRACK, {'track_idx': sel - 1}))
                else:
                    print("Invalid track number")
            except ValueError: 
                print("Invalid command")

def main():
    parser = argparse.ArgumentParser(
        description="Ultimate HiFi Audio Player v4.8.5 - Multi-Format + USB + AAC/MP4/DSF Support",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""
Examples:
%(prog)s --dir /music/
%(prog)s --dir /music/ --usb
%(prog)s --dir /music/ --usb --device 2
%(prog)s --dir /music/ --list-devices
%(prog)s --dir /music/ --debug

Dependencies:
  faad2: brew install faad2 (macOS) or apt install faad2 (Linux)
  mutagen: pip install mutagen (optional, for metadata)
        """
    )
    
    parser.add_argument("--dir", required=True, help="Directory with audio files")
    parser.add_argument("--bind-host", default="0.0.0.0", help="HTTP server bind host")
    parser.add_argument("--port", type=int, default=8000, help="HTTP server port")
    parser.add_argument("--advertise-host", default=None, help="Host/IP in URLs for renderer")
    parser.add_argument("--discover-timeout", type=int, default=5, help="SSDP discovery timeout (s)")
    parser.add_argument("--usb", action="store_true", help="Start in USB mode")
    parser.add_argument("--device", type=int, default=None, help="USB device index")
    parser.add_argument("--list-devices", action="store_true", help="List USB devices and exit")
    parser.add_argument("--debug", action="store_true", help="Enable debug logging")
    parser.add_argument("--pcm-backend", choices=["auto", "alsa", "portaudio"], default=None,
                        help="USB mode PCM/DoP output engine (default: auto = ALSA hw: direct, "
                             "PortAudio as fallback)")
    parser.add_argument("--alsa-device", default=None, metavar="NAME",
                        help="ALSA device for native DSD in USB mode, e.g. hw:CARD=iDSD,DEV=0 "
                             "(same string as the 'device' line of MPD's alsa output)")
    parser.add_argument("--probe-alsa", nargs="?", const="auto", default=None, metavar="HWNAME",
                        help="Show which formats/rates an ALSA device offers (e.g. hw:2,0) and exit; "
                             "without a value all PortAudio 'hw:' devices are probed")
    
    args = parser.parse_args()
    if args.alsa_device:
        USB_DAC_CONFIG['alsa_device'] = args.alsa_device
    if args.pcm_backend:
        USB_DAC_CONFIG['pcm_backend'] = args.pcm_backend

    if args.probe_alsa:
        targets = []
        if args.probe_alsa == "auto":
            if USB_DEVICES_QUERYABLE:
                for d in sd.query_devices():
                    m = re.search(r'\((hw:\d+,\d+)\)', d['name'])
                    if m and d['max_output_channels'] > 0:
                        targets.append((m.group(1), d['name']))
        else:
            targets.append((args.probe_alsa, ""))
        if not targets:
            print("No ALSA hw: devices found.")
        for hw, label in targets:
            print(f"\n{hw}  {label}")
            try:
                print("  " + probe_alsa_device(hw).replace(" | ", "\n  "))
            except Exception as e:
                print(f"  probe failed: {e}")
        sys.exit(0)

    if args.list_devices:
        if USB_DEVICES_QUERYABLE:
            print(f"\n{'='*80}")
            print("AVAILABLE USB AUDIO DEVICES")
            print(f"{'='*80}")
            dacs = list_usb_dacs(debug=args.debug)
            if dacs:
                for dac in dacs:
                    print(f"[{dac['index']}] {dac['name']}")
                    print(f" {dac['channels']}ch @ {dac['sample_rate']}Hz ({dac['hostapi']})")
            else:
                print("No USB audio devices found")
            print(f"{'='*80}\n")
        else:
            print("USB device enumeration not available")
        return
    
    advertise_host = args.advertise_host or get_lan_advertise_ip()
    if advertise_host in ("0.0.0.0", "127.0.0.1"):
        advertise_host = get_lan_advertise_ip() or advertise_host
    
    print(f"\n{'='*80}")
    print("HIFI AUDIO PLAYER v4.8.5 - MULTI-FORMAT + USB + AAC/MP4/DSF SUPPORT")
    print(f"{'='*80}")
    print("Architecture: Command Queue + 970ms Polling (Wireshark)")
    print("Formats: WAV, AIFF, MP3, FLAC, AAC, M4A, MP4, DSF")
    print("Streaming: AAC/MP4 via faad2 | DSF as DoP WAV")
    print("Modes: UPnP Network + USB Direct")
    print(f"{'='*80}\n")
    
    playback_mode = PlaybackMode.USB_DIRECT if args.usb else PlaybackMode.UPNP_NETWORK
    usb_device_index = args.device
    usb_device_name = ""
    
    if args.usb and USB_DEVICES_QUERYABLE:
        if usb_device_index is None:
            idx, device = find_dac(debug=args.debug)
            if idx is not None:
                usb_device_index = idx
                usb_device_name = device['name']
                print(f"✓ Auto-detected USB Device: {usb_device_name}")
            else:
                print("✗ No USB DAC found, falling back to UPnP mode")
                playback_mode = PlaybackMode.UPNP_NETWORK
        else:
            dacs = list_usb_dacs()
            matching = [d for d in dacs if d['index'] == usb_device_index]
            if matching:
                usb_device_name = matching[0]['name']
                print(f"✓ Using USB Device {usb_device_index}: {usb_device_name}")
            else:
                print(f"✗ USB Device {usb_device_index} not found, falling back to UPnP mode")
                playback_mode = PlaybackMode.UPNP_NETWORK
    
    SHARED_STATE.update({
        'playback_mode': playback_mode,
        'usb_device_index': usb_device_index,
        'usb_device_name': usb_device_name
    })
    
    av_transport_url = None
    connection_mgr_url = None
    httpd = None
    
    if playback_mode == PlaybackMode.USB_DIRECT:
        print(f"[USB Mode] ✓ Ready for USB playback (no UPnP needed)")
        print(f"[USB Mode] ℹ No network connection required")
        
        ensure_mime_types()
        
    elif playback_mode == PlaybackMode.UPNP_NETWORK:
        print(f"[HTTP] Advertised host: {advertise_host}")
        ensure_mime_types()
        
        try:
            httpd = start_http_server(args.dir, args.bind_host, args.port, debug=args.debug)
        except OSError as e:
            print(f"Error starting HTTP server: {e}")
            return
        
        print("Searching for UPnP renderers...")
        devices = discover_upnp_devices("urn:schemas-upnp-org:device:MediaRenderer:1",
                                        timeout=args.discover_timeout, debug=args.debug)
        
        if not devices:
            print("✗ No UPnP devices found.")
            
            if USB_DEVICES_QUERYABLE:
                idx, device = find_dac(debug=args.debug)
                if idx is not None:
                    print(f"✓ Falling back to USB mode: {device['name']}")
                    playback_mode = PlaybackMode.USB_DIRECT
                    usb_device_index = idx
                    usb_device_name = device['name']
                    SHARED_STATE.update({
                        'playback_mode': playback_mode,
                        'usb_device_index': usb_device_index,
                        'usb_device_name': usb_device_name
                    })
                else:
                    print("✗ No USB devices either. Cannot proceed.")
                    if httpd:
                        httpd.shutdown()
                    return
            else:
                print("✗ USB fallback not available. Cannot proceed.")
                if httpd:
                    httpd.shutdown()
                return
        else:
            for desc_url in devices:
                av_transport_url, connection_mgr_url = get_service_urls(desc_url, debug=args.debug)
                if av_transport_url:
                    print(f"✓ AVTransport: {av_transport_url}")
                if connection_mgr_url:
                    print(f"✓ ConnectionManager: {connection_mgr_url}")
                if av_transport_url:
                    break
            
            if not av_transport_url:
                print("✗ No UPnP renderer with AVTransport found")
                if httpd:
                    httpd.shutdown()
                return
    
    else:
        print("✗ Invalid playback mode")
        return
    
    files = list_audio_files(args.dir)
    if not files:
        print("No audio files found")
        if httpd:
            httpd.shutdown()
        return
    
    print(f"\nFound {len(files)} audio files")
    
    print("\n[Threading] Starting Command Worker...")
    command_worker = CommandWorkerThread(
        av_transport_url, files, args.dir, advertise_host, args.port, debug=args.debug
    )
    command_worker.start()
    
    print("[Threading] Starting Polling Thread (970ms interval)...")
    polling_thread = PollingThread(av_transport_url, interval_ms=970, debug=args.debug)
    polling_thread.start()
    
    print("[Threading] All threads started\n")
    
    try:
        interactive_ui(files, polling_thread, command_worker, debug=args.debug)
    
    except KeyboardInterrupt:
        print("\n\nInterrupted by user.")

    finally:
        print("\n[Shutdown] Stopping threads...")
        polling_thread.stop()
        command_worker.stop()
        
        print("[Shutdown] Stopping HTTP server...")
        try:
            if httpd:
                httpd.shutdown()
        except Exception:
            pass
        
        print("[Shutdown] Clean exit")


if __name__ == "__main__":
    main()
