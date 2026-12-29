#!/usr/bin/env python3
"""Comment-stripped live upstream security surface auditor for RustCrypto/password-hashes argon2.

Audits every core RFC 9106 security invariant in `third_party/password-hashes/argon2/src/*.rs`
(comment-and-literal stripped), dynamically computing `unpatched_count` and
`auto_embargo_latched = (unpatched_count > 0)` (fail-closed on missing checkout).
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from trust_audit import strip_rust_comments_and_mask_literals  # noqa: E402

SURFACE_CHECKS: list[dict[str, str]] = [
    {
        "id": "S01_PARAMS_M_GE_8P",
        "file": "argon2/src/params.rs",
        "pattern": r"if\s+m_cost\s*<\s*p_cost\s*\*\s*8\s*\{\s*return\s+Err\(Error::MemoryTooLittle\);",
        "description": "RFC 9106 m_cost >= 8 * p_cost guard in Params::new",
    },
    {
        "id": "S02_PARAMS_T_GE_1",
        "file": "argon2/src/params.rs",
        "pattern": r"if\s+t_cost\s*<\s*Params::MIN_T_COST\s*\{\s*return\s+Err\(Error::TimeTooSmall\);",
        "description": "RFC 9106 t_cost >= 1 guard in Params::new",
    },
    {
        "id": "S03_PARAMS_P_BOUNDS",
        "file": "argon2/src/params.rs",
        "pattern": r"if\s+p_cost\s*<\s*Params::MIN_P_COST\s*\{[\s\S]*?if\s+p_cost\s*>\s*Params::MAX_P_COST\s*\{",
        "description": "RFC 9106 1 <= p_cost <= 0xFFFFFF guard in Params::new",
    },
    {
        "id": "S04_ARGON2ID_PASS0_SPLIT",
        "file": "argon2/src/lib.rs",
        "pattern": r"self\.algorithm\s*==\s*Algorithm::Argon2id\s*&&\s*pass\s*==\s*0\s*&&\s*slice\s*<\s*SYNC_POINTS\s*/\s*2",
        "description": "RFC 9106 Argon2id Pass-0 (slice < 2) data-independent addressing split",
    },
    {
        "id": "S05_H0_LEN_PREFIXES",
        "file": "argon2/src/lib.rs",
        "pattern": r"digest\.update\(\(pwd\.len\(\)\s+as\s+u32\)\.to_le_bytes\(\)\);\s*digest\.update\(pwd\);\s*digest\.update\(\(salt\.len\(\)\s+as\s+u32\)\.to_le_bytes\(\)\);\s*digest\.update\(salt\);",
        "description": "RFC 9106 §3.2 H_0 LE32 length-prefixed password and salt framing",
    },
    {
        "id": "S06_HPRIME_SHORT_VS_LONG",
        "file": "argon2/src/blake2b_long.rs",
        "pattern": r"if\s+out\.is_empty\(\)\s*\{[\s\S]*?Blake2bVarCore::new\(out\.len\(\)\)[\s\S]*?while\s+out\.len\(\)\s*>\s*64\s*\{",
        "description": "RFC 9106 §3.3 H' <= 64 B vs > 64 B variable-length BLAKE2b chain",
    },
    {
        "id": "S07_QUADRATIC_REF_MAPPING",
        "file": "argon2/src/lib.rs",
        "pattern": r"reference_area_size\s*-\s*1\s*-\s*\(\(reference_area_size\s+as\s+u64\s*\*\s*map\)\s*>>\s*32\)\s*as\s+usize",
        "description": "RFC 9106 §3.4.2 quadratic reference-block mapping inside [0, |W|)",
    },
    {
        "id": "S08_SEGMENT_VIEW_ISOLATION",
        "file": "argon2/src/memory.rs",
        "pattern": r"assert!\(index\s*<\s*self\.inner\.block_count\);\s*assert!\(self\.inner\.lane_of\(index\)\s*==\s*self\.lane\s*\|\|\s*self\.inner\.slice_of\(index\)\s*!=\s*self\.slice\);",
        "description": "RFC 9106 §3.4 runtime bounds and concurrent-slice isolation assertion",
    },
]


def run_live_audit(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    upstream = repo_root / "third_party" / "password-hashes"
    if not upstream.is_dir():
        return {
            "schema_version": "argon2-live-audit-v1",
            "ok": False,
            "error": "MISSING_THIRD_PARTY_CHECKOUT",
            "total_checks": len(SURFACE_CHECKS),
            "passed_checks": 0,
            "unpatched_count": len(SURFACE_CHECKS),
            "auto_embargo_latched": True,
            "checks": [],
        }

    checks: list[dict[str, Any]] = []
    passed = 0
    for item in SURFACE_CHECKS:
        fp = upstream / item["file"]
        if not fp.is_file():
            checks.append({"id": item["id"], "file": item["file"], "passed": False, "error": "MISSING_FILE"})
            continue
        raw = fp.read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
        stripped = strip_rust_comments_and_mask_literals(raw, mask_strings=False)
        hit = re.search(item["pattern"], stripped) is not None
        if hit:
            passed += 1
        checks.append(
            {
                "id": item["id"],
                "file": item["file"],
                "description": item["description"],
                "passed": hit,
            }
        )

    unpatched = len(SURFACE_CHECKS) - passed
    embargo = unpatched > 0
    return {
        "schema_version": "argon2-live-audit-v1",
        "project": "RustCrypto/password-hashes",
        "crate": "argon2",
        "total_checks": len(SURFACE_CHECKS),
        "passed_checks": passed,
        "unpatched_count": unpatched,
        "auto_embargo_latched": embargo,
        "all_enforced_guards_intact": unpatched == 0,
        "ok": unpatched == 0,
        "checks": checks,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Live RFC 9106 security surface audit for RustCrypto argon2")
    parser.add_argument("--write", default="", help="Optional JSON output path")
    args = parser.parse_args(argv)

    rep = run_live_audit(REPO_ROOT)
    payload = json.dumps(rep, indent=2) + "\n"
    if args.write:
        out = Path(args.write)
        if not out.is_absolute():
            out = REPO_ROOT / out
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(payload, encoding="utf-8", newline="\n")
    print(payload, end="")
    return 0 if rep["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
