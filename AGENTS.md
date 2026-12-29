# Argon2CodeCert Agent Guidelines

## Hard Invariants
- **Pure-`Init` Lean `4.37.0`**: `0` Mathlib, `0 sorryAx`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound` (`<= {propext}`). Keep 100% of statement-referenced defs in `lean/Argon2CodeCert/Spec/*.lean` (`Proofs/*.lean` strictly theorems only -> Kernel #6 `PASS_TRUSTED_CLOSURE`).
- **Anti-Goodhart Dual-TCB**: Keep `Spec/SecuritySpec.lean` (and its transitive project-owned import closure) `<= 5.0%` ex-vendor (`85` LOC = `1.59%`), excluding vendored `ConstellationCoreSingle.lean` (`v3.0.0`).
- **Safe Rust & LF Hygiene**: All `rust_harness/` `.rs` files require `#![forbid(unsafe_code)]` with `0` `unsafe`; keep 100% LF endings and zero workstation/temp paths in committed artifacts.
- **CPU-Only & Local-Only**: Always set `CUDA_VISIBLE_DEVICES=-1`, `ELAN_NO_UPDATE=1`, `CONNECTOME_DISABLE_LEDGER=1`; keep `third_party/password-hashes` strictly read-only.

## Verification Commands
Run from repository root (`argon2-codecert/`):
```bash
python -B scripts/pin_upstream.py --verify
(cd lean && lake build && lake env lean -DwarningAsError=true -Dwarn.sorry=true VerifyAxioms.lean && lake env lean -DwarningAsError=true -Dwarn.sorry=true Challenge.lean)
cargo test --release --manifest-path rust_harness/Cargo.toml --offline --locked -- --nocapture --test-threads=1
python -B scripts/trust_audit.py self-test && python -B scripts/trust_audit.py boundary
python -B scripts/audit_live_argon2.py
python -B scripts/verify_all.py --strict
pytest tests/ -v -p no:cacheprovider && ruff check --no-cache scripts tests
```
