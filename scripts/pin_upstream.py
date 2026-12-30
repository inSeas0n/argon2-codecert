#!/usr/bin/env python3
"""Read-only upstream pin and LF-canonical SHA-256 verifier for RustCrypto/password-hashes (argon2)."""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
UPSTREAM_URL = "https://github.com/RustCrypto/password-hashes.git"
UPSTREAM_DIR = REPO_ROOT / "third_party" / "password-hashes"
PIN_PATH = REPO_ROOT / "artifacts" / "upstream_pin.json"

CORE_SECURITY_FILES = [
    "argon2/Cargo.toml",
    "argon2/src/lib.rs",
    "argon2/src/params.rs",
    "argon2/src/algorithm.rs",
    "argon2/src/version.rs",
    "argon2/src/blake2b_long.rs",
    "argon2/src/block.rs",
    "argon2/src/memory.rs",
    "argon2/src/error.rs",
]


def lf_sha256(path: Path) -> str:
    data = path.read_bytes().replace(b"\r\n", b"\n")
    return hashlib.sha256(data).hexdigest()


def build_clone_cmd(upstream_dir: Path | None = None, platform: str | None = None) -> list[str]:
    target = UPSTREAM_DIR if upstream_dir is None else upstream_dir
    plat = sys.platform if platform is None else platform
    cmd = ["git"]
    if plat == "win32":
        cmd.extend(["-c", "http.sslBackend=openssl"])
    cmd.extend(["clone", "--depth", "1", "--branch", "master", UPSTREAM_URL, str(target)])
    return cmd


def ensure_clone(commit: str | None = None) -> str:
    if not UPSTREAM_DIR.exists():
        UPSTREAM_DIR.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(build_clone_cmd(), check=True)
        if sys.platform == "win32":
            subprocess.run(
                ["git", "-C", str(UPSTREAM_DIR), "config", "http.sslBackend", "openssl"],
                check=True,
            )
    if commit:
        head = subprocess.check_output(
            ["git", "-C", str(UPSTREAM_DIR), "rev-parse", "HEAD"], text=True
        ).strip()
        if head != commit:
            subprocess.run(
                ["git", "-C", str(UPSTREAM_DIR), "fetch", "--depth", "1", "origin", commit],
                check=True,
            )
            subprocess.run(
                ["git", "-C", str(UPSTREAM_DIR), "checkout", "--detach", commit],
                check=True,
            )
    return subprocess.check_output(
        ["git", "-C", str(UPSTREAM_DIR), "rev-parse", "HEAD"], text=True
    ).strip()


def compute_pin_record() -> dict[str, Any]:
    commit_sha = subprocess.check_output(
        ["git", "-C", str(UPSTREAM_DIR), "rev-parse", "HEAD"], text=True
    ).strip()
    commit_date = subprocess.check_output(
        ["git", "-C", str(UPSTREAM_DIR), "show", "-s", "--format=%cI", "HEAD"], text=True
    ).strip()
    cargo_toml = (UPSTREAM_DIR / "argon2" / "Cargo.toml").read_text(encoding="utf-8")
    crate_version = "unknown"
    license_str = "MIT OR Apache-2.0"
    for ln in cargo_toml.splitlines():
        s = ln.strip()
        if s.startswith("version ="):
            crate_version = s.split("=", 1)[1].strip().strip('"')
        elif s.startswith("license ="):
            license_str = s.split("=", 1)[1].strip().strip('"')

    file_sha256: dict[str, str] = {}
    missing: list[str] = []
    for rel in CORE_SECURITY_FILES:
        fp = UPSTREAM_DIR / rel
        if not fp.is_file():
            missing.append(rel)
            continue
        file_sha256[rel] = lf_sha256(fp)
    if missing:
        raise FileNotFoundError(f"Missing core argon2 files: {missing}")

    return {
        "schema_version": "upstream-pin-v1",
        "project": "RustCrypto/password-hashes",
        "crate": "argon2",
        "upstream_url": UPSTREAM_URL,
        "branch": "master",
        "commit_sha": commit_sha,
        "commit_date": commit_date,
        "crate_version": crate_version,
        "license": license_str,
        "hash_normalization": "lf-canonical-sha256",
        "files": list(file_sha256.keys()),
        "file_sha256": file_sha256,
    }


def verify_pin() -> tuple[bool, dict[str, Any]]:
    if not PIN_PATH.is_file():
        return False, {"ok": False, "error": "MISSING_UPSTREAM_PIN_JSON"}
    expected = json.loads(PIN_PATH.read_text(encoding="utf-8"))
    if not UPSTREAM_DIR.is_dir():
        return False, {"ok": False, "error": "MISSING_THIRD_PARTY_CHECKOUT"}
    actual_sha = subprocess.check_output(
        ["git", "-C", str(UPSTREAM_DIR), "rev-parse", "HEAD"], text=True
    ).strip()
    dirty = subprocess.check_output(
        ["git", "-C", str(UPSTREAM_DIR), "status", "--porcelain"], text=True
    ).strip()
    mismatches: list[dict[str, str]] = []
    for rel, exp_dig in expected["file_sha256"].items():
        fp = UPSTREAM_DIR / rel
        if not fp.is_file():
            mismatches.append({"file": rel, "error": "MISSING"})
            continue
        got = lf_sha256(fp)
        if got != exp_dig:
            mismatches.append({"file": rel, "expected": exp_dig, "actual": got})

    ok = (
        actual_sha == expected["commit_sha"]
        and dirty == ""
        and len(mismatches) == 0
        and len(expected["file_sha256"]) == len(CORE_SECURITY_FILES)
    )
    return ok, {
        "ok": ok,
        "project": expected["project"],
        "crate": expected["crate"],
        "commit_sha": actual_sha,
        "expected_commit_sha": expected["commit_sha"],
        "upstream_clean": dirty == "",
        "verified_files": len(expected["file_sha256"]) - len(mismatches),
        "total_files": len(expected["file_sha256"]),
        "mismatches": mismatches,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Pin or verify RustCrypto/password-hashes argon2 read-only checkout")
    parser.add_argument("--pin", action="store_true", help="Clone (if absent) and write artifacts/upstream_pin.json")
    parser.add_argument("--verify", action="store_true", help="Verify third_party/password-hashes against artifacts/upstream_pin.json")
    parser.add_argument("--commit", default=None, help="Optional exact 40-char commit SHA to checkout")
    args = parser.parse_args(argv)

    if args.pin:
        ensure_clone(args.commit)
        rec = compute_pin_record()
        PIN_PATH.parent.mkdir(parents=True, exist_ok=True)
        PIN_PATH.write_text(json.dumps(rec, indent=2) + "\n", encoding="utf-8", newline="\n")
        print(json.dumps(rec, indent=2))
        return 0

    if args.verify:
        ok, report = verify_pin()
        print(json.dumps(report, indent=2))
        return 0 if ok else 1

    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
