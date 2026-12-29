"""Diffo Differential Golden-Vector Parity & Planted-Mutant Control Suite for Argon2CodeCert.

Verifies:
  1. Live Lean 4.37.0 `emit_golden_vectors --stdout` matches tracked `artifacts/golden_vectors.json` byte-for-byte.
  2. Live `#![forbid(unsafe_code)]` Rust harness executes all 160 balanced accept+reject vectors against
     live `RustCrypto/password-hashes` `argon2 v0.6.0` (`agreement_rate = 1.0`, `pearson_r = 1.0`, `0` mismatches).
  3. Live Diffo tampered-JSON mutants (flipping BOTH `lean_accept` and `expected_accept` on accept and reject rows)
     fail closed with `FAIL_PARITY_MISMATCH` and report the live Rust runtime verdict (`rust=true` / `rust=false`).
"""

from __future__ import annotations

import json
import os
import subprocess
import tempfile
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent


def _clean_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"
    env["RUSTC_WRAPPER"] = ""
    env["CARGO_BUILD_RUSTC_WRAPPER"] = ""
    env["CARGO_BUILD_JOBS"] = "4"
    return env


def test_diffo_lean_emit_matches_golden_artifact() -> None:
    emitted = subprocess.check_output(
        ["lake", "exe", "emit_golden_vectors", "--stdout"],
        cwd=str(REPO_ROOT / "lean"),
        env=_clean_env(),
        timeout=360,
    )
    disk = (REPO_ROOT / "artifacts" / "golden_vectors.json").read_bytes()
    assert b"\r" not in emitted
    assert emitted.endswith(b"\n") and not emitted.endswith(b"\n\n")
    assert emitted == disk
    corpus = json.loads(emitted.decode("utf-8"))
    assert corpus["total_vectors"] == 160
    assert corpus["accept_vectors"] == 80
    assert corpus["reject_vectors"] == 80
    assert all(v["lean_accept"] == v["expected_accept"] for v in corpus["vectors"])


def test_diffo_live_argon2_parity_and_planted_mutants() -> None:
    if not (REPO_ROOT / "third_party" / "password-hashes").is_dir():
        pytest.skip("third_party/password-hashes not present")

    manifest = REPO_ROOT / "rust_harness" / "Cargo.toml"
    pos = subprocess.run(
        [
            "cargo",
            "test",
            "--offline",
            "--locked",
            "--manifest-path",
            str(manifest),
            "--test",
            "golden_vectors_parity",
            "--",
            "--nocapture",
            "--test-threads=1",
        ],
        cwd=str(REPO_ROOT),
        env=_clean_env(),
        capture_output=True,
        text=True,
        timeout=360,
    )
    assert pos.returncode == 0, pos.stdout + pos.stderr
    assert "checked_vectors=160 agreed=160 agreement_rate=1.000000 pearson_r=1.000000 mismatches=0" in pos.stdout

    raw = (REPO_ROOT / "artifacts" / "golden_vectors.json").read_text(encoding="utf-8")

    # Mutant 1 (ACCEPT row PS-01): flip BOTH lean_accept and expected_accept -> false
    mut_acc = json.loads(raw)
    assert mut_acc["vectors"][0]["id"] == "PS-01"
    assert mut_acc["vectors"][0]["expected_accept"] is True
    mut_acc["vectors"][0]["expected_accept"] = False
    mut_acc["vectors"][0]["lean_accept"] = False

    # Mutant 2 (REJECT row PS-19, m=8 < 8*p=16): flip BOTH lean_accept and expected_accept -> true
    mut_rej = json.loads(raw)
    idx_ps19 = next(i for i, v in enumerate(mut_rej["vectors"]) if v["id"] == "PS-19")
    assert mut_rej["vectors"][idx_ps19]["expected_accept"] is False
    mut_rej["vectors"][idx_ps19]["expected_accept"] = True
    mut_rej["vectors"][idx_ps19]["lean_accept"] = True

    with tempfile.TemporaryDirectory(prefix="w92i_argon2_diffo_mut_") as td:
        tdp = Path(td)
        for fname, payload, expected_rust in [
            ("mut_acc.json", mut_acc, "rust=true"),
            ("mut_rej.json", mut_rej, "rust=false"),
        ]:
            mpath = tdp / fname
            mpath.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
            env = _clean_env()
            env["ARGON2_CODECERT_GOLDEN_JSON"] = str(mpath)
            res = subprocess.run(
                [
                    "cargo",
                    "test",
                    "--offline",
                    "--locked",
                    "--manifest-path",
                    str(manifest),
                    "--test",
                    "golden_vectors_parity",
                    "--",
                    "--nocapture",
                    "--test-threads=1",
                ],
                cwd=str(REPO_ROOT),
                env=env,
                capture_output=True,
                text=True,
                timeout=360,
            )
            combined = (res.stdout or "") + "\n" + (res.stderr or "")
            assert res.returncode != 0, f"Planted mutant {fname} unexpectedly passed!"
            assert "FAIL_PARITY_MISMATCH" in combined
            assert expected_rust in combined
