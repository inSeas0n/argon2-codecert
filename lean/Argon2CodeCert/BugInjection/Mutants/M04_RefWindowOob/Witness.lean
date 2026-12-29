import Argon2CodeCert.Spec.SecuritySpec
import Argon2CodeCert.Spec.RefBlockIndex

namespace Argon2CodeCert.BugInjection.M04_RefWindowOob

open ConstellationCore.CryptoPrim
open Argon2CodeCert.Spec

/-- Mutant quadratic reference-block mapping dropping `- 1` from `reference_area_size - 1 - y`,
    producing `z = |W|` out of `[0, |W|)` and violating cross-lane slice isolation when `J_1 = 0`. -/
def buggyMapQuadratic (w j1 : Nat) : Nat :=
  let x := (j1 * j1) / POW32
  let y := (w * x) / POW32
  w - y

def buggyRefLaneIndex (pass slice segLen block : Nat) (sameLane : Bool) (j1 : Nat) : Nat :=
  let w := referenceAreaSize pass slice segLen block sameLane
  let z := buggyMapQuadratic w j1
  let startPos := startPosition pass slice segLen
  (startPos + z) % (ARGON2_SYNC_POINTS * segLen)

def cleanMapQuadratic (w j1 : Nat) : Nat := mapQuadratic w j1
def cleanRefLaneIndex (pass slice segLen block : Nat) (sameLane : Bool) (j1 : Nat) : Nat :=
  refLaneIndex pass slice segLen block sameLane j1

def witnessPass : Nat := 0
def witnessSlice : Nat := 1
def witnessSegLen : Nat := 4
def witnessBlock : Nat := 1
def witnessSameLane : Bool := false
def witnessJ1 : Nat := 0

end Argon2CodeCert.BugInjection.M04_RefWindowOob
