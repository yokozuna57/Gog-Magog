#!/usr/bin/env python3
"""Verify the exact source/configuration digest from the archived Lean audit.
既存の Lean 検証記録のソース・設定ハッシュを照合する。"""
from pathlib import Path
from hashlib import sha256

root = Path(__file__).resolve().parent.parent
files = [
    *root.glob("GogMagog/**/*.lean"),
    *(root / name for name in (
        "GogMagog.lean", "Audit.lean", "lean-toolchain",
        "lakefile.toml", "lake-manifest.json"))
]
h = sha256()
for p in sorted(files, key=lambda p: p.relative_to(root).as_posix()):
    h.update(p.relative_to(root).as_posix().encode("utf-8") + b"\0")
    h.update(p.read_bytes() + b"\0")
actual = h.hexdigest()
expected = "54e2e713fe7e6f9a6d1c272a05904d6f5cab1b015071a004b05e7ef11992220a"
print(f"Files: {len(files)}")
print(f"SHA-256: {actual}")
if len(files) != 291 or actual != expected:
    raise SystemExit("Source/configuration digest differs from the recorded verification.")
print("Matches the archived verification record.")
