import Argon2CodeCert.Spec.H0AndHPrime

open Argon2CodeCert.Spec

/-- Negative control 04: `H'` MUST reject zero output length `T = 0`. -/
theorem neg_04_hprime_zero_len_rejected : hPrimeTotalLen 0 = some 0 := by decide
