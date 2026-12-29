import Argon2CodeCert.Spec.SecuritySpec
import Argon2CodeCert.Spec.RefBlockIndex
import Argon2CodeCert.Proofs.RefBlockIndexProofs
import Argon2CodeCert.BugInjection.Mutants.M04_RefWindowOob.Witness

namespace Argon2CodeCert.BugInjection.M04_RefWindowOob

open ConstellationCore.CryptoPrim
open Argon2CodeCert.Spec
open Argon2CodeCert.Proofs

theorem clean_satisfies_spec :
    RefBlockWindowNoOverwriteSpec referenceAreaSize cleanMapQuadratic cleanRefLaneIndex :=
  ref_block_window_no_overwrite_spec_sound

theorem disproof_buggy_violates_spec :
    ¬ RefBlockWindowNoOverwriteSpec referenceAreaSize buggyMapQuadratic buggyRefLaneIndex := by
  intro hspec
  have hinst := hspec witnessPass witnessSlice witnessSegLen witnessBlock witnessSameLane witnessJ1
    (by decide) (by decide) (by decide) (fun _ hs => by cases hs) (by unfold POW32; decide)
  have hlt := hinst.2.1
  have hval : buggyMapQuadratic (referenceAreaSize witnessPass witnessSlice witnessSegLen witnessBlock witnessSameLane) witnessJ1 = 4 := rfl
  have hw : referenceAreaSize witnessPass witnessSlice witnessSegLen witnessBlock witnessSameLane = 4 := rfl
  rw [hval, hw] at hlt
  exact Nat.lt_irrefl 4 hlt

end Argon2CodeCert.BugInjection.M04_RefWindowOob
