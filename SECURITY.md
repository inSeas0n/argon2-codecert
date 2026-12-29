# Security Policy & Upstream Disclosure Channels

## Scope & Live Upstream Audit Status

`Argon2CodeCert` formally verifies RFC 9106 memory-hard password-hashing invariants of the RustCrypto **`argon2`** crate (`https://github.com/RustCrypto/password-hashes`), pinned read-only at commit `b26f94fc39afe15839caef7d5dd1a505f2d10a4a` (`v0.6.0`, `MIT OR Apache-2.0`).

Our automated comment-stripped static audit (`scripts/audit_live_argon2.py` -> `artifacts/live_audit_report.json`) and live `160/160` safe-Rust differential parity suite confirmed **`8/8` RFC 9106 security guards intact** in pinned upstream `argon2 v0.6.0` (`unpatched_count = 0`, `auto_embargo_latched = false`). All four BugInjection patches (`mutants/m01..m04.diff`) are synthetic defensive mutation controls executed strictly inside ephemeral `TemporaryDirectory()` copies to verify non-vacuity and detector sensitivity.

## Upstream Security Policy (Verbatim Contact Information)

If you discover a security vulnerability in `RustCrypto/password-hashes` (`argon2`), please report it privately through RustCrypto's official security advisory channel rather than a public issue:

- **Upstream Repository**: https://github.com/RustCrypto/password-hashes
- **Private Security Advisory**: https://github.com/RustCrypto/password-hashes/security/advisories/new
- **Disclosure Window**: Per RustCrypto's `SECURITY.md`, security updates are applied to the most recent release and the volunteer maintainers request at least 90 days to work on a fix before public exposure.

## Reporting Issues in Argon2CodeCert

For soundness bugs, formal specification defects, or verification-harness issues in `Argon2CodeCert` itself, contact the author via ORCID `0009-0007-1081-324X`.
