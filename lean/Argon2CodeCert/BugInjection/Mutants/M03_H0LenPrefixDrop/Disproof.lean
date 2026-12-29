import Argon2CodeCert.Spec.SecuritySpec
import Argon2CodeCert.Spec.H0AndHPrime
import Argon2CodeCert.Proofs.H0AndHPrimeProofs
import Argon2CodeCert.BugInjection.Mutants.M03_H0LenPrefixDrop.Witness

namespace Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop

open Argon2CodeCert.Spec
open Argon2CodeCert.Proofs

theorem clean_satisfies_spec :
    H0AndHPrimeBindingSpec cleanEncodeH0Pair hPrimeTotalLen hPrimeBlockCount :=
  h0_and_hprime_binding_spec_sound

theorem disproof_buggy_violates_spec :
    ¬ H0AndHPrimeBindingSpec buggyEncodeH0Pair hPrimeTotalLen hPrimeBlockCount := by
  intro hspec
  have hcol : buggyEncodeH0Pair witnessPwd1 witnessSalt1 =
      buggyEncodeH0Pair witnessPwd2 witnessSalt2 := rfl
  have hp := (hspec.1 witnessPwd1 witnessSalt1 witnessPwd2 witnessSalt2 hcol).1
  have hne : witnessPwd1 ≠ witnessPwd2 := by decide
  exact hne hp

end Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop
