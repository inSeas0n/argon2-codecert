import Argon2CodeCert.Spec.SecuritySpec
import Argon2CodeCert.Spec.AddressingMode
import Argon2CodeCert.Proofs.AddressingModeProofs
import Argon2CodeCert.BugInjection.Mutants.M02_Argon2idPass0Bypass.Witness

namespace Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass

open Argon2CodeCert.Spec
open Argon2CodeCert.Proofs

theorem clean_satisfies_spec :
    Argon2idSideChannelSplitSpec cleanDataIndependentAddressing :=
  argon2id_side_channel_split_spec_sound

theorem disproof_buggy_violates_spec :
    ¬ Argon2idSideChannelSplitSpec buggyDataIndependentAddressing := by
  intro hspec
  have hm := hspec.2.2.1 witnessSlice0 (by decide : witnessSlice0 < 2)
  have hbug : buggyDataIndependentAddressing 2 0 witnessSlice0 = false := rfl
  rw [hbug] at hm
  exact Bool.noConfusion hm

end Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass
