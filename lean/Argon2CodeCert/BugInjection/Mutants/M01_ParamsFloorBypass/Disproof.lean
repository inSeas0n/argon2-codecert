import Argon2CodeCert.Spec.SecuritySpec
import Argon2CodeCert.Spec.ParamsSegment
import Argon2CodeCert.Proofs.ParamsSegmentProofs
import Argon2CodeCert.BugInjection.Mutants.M01_ParamsFloorBypass.Witness

namespace Argon2CodeCert.BugInjection.M01_ParamsFloorBypass

open Argon2CodeCert.Spec
open Argon2CodeCert.Proofs

theorem clean_satisfies_spec :
    Rfc9106ParamsSegmentSpec cleanValidateParams segmentLength laneLength blockCount :=
  rfc9106_params_segment_spec_sound

theorem disproof_buggy_violates_spec :
    ¬ Rfc9106ParamsSegmentSpec buggyValidateParams segmentLength laneLength blockCount := by
  intro hspec
  have hlt : witnessM < 8 * witnessP := by decide
  have hm := hspec.1 witnessM witnessT witnessP witnessTag hlt
  have hbug : buggyValidateParams witnessM witnessT witnessP witnessTag = true := rfl
  rw [hbug] at hm
  exact Bool.noConfusion hm

end Argon2CodeCert.BugInjection.M01_ParamsFloorBypass
