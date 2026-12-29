import Argon2CodeCert.Spec.AddressingMode

open Argon2CodeCert.Spec

/-- Negative control 05: Argon2id Pass 0 Slice 1 MUST NOT use data-dependent addressing. -/
theorem neg_05_argon2id_pass0_slice1_not_dependent :
    dataIndependentAddressing 2 0 1 = false := by decide
