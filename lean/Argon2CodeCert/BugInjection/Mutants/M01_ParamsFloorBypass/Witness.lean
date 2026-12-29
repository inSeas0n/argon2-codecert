import Argon2CodeCert.Spec.SecuritySpec
import Argon2CodeCert.Spec.ParamsSegment

namespace Argon2CodeCert.BugInjection.M01_ParamsFloorBypass

open Argon2CodeCert.Spec

/-- Mutant `Params::new` weakening `m_cost < 8 * p_cost` to `4 * p_cost` and dropping `t_cost < 1`. -/
def buggyValidateParams (m t p tag : Nat) : Bool :=
  decide (
    ARGON2_MIN_M_COST ≤ m ∧ m ≤ ARGON2_MAX_M_COST ∧
    ARGON2_MIN_P_COST ≤ p ∧ p ≤ ARGON2_MAX_P_COST ∧
    4 * p ≤ m ∧
    t ≤ ARGON2_MAX_T_COST ∧
    ARGON2_MIN_TAG_LEN ≤ tag ∧ tag ≤ ARGON2_MAX_TAG_LEN
  )

def cleanValidateParams (m t p tag : Nat) : Bool :=
  validateParams m t p tag

def witnessM : Nat := 8
def witnessT : Nat := 1
def witnessP : Nat := 2
def witnessTag : Nat := 32

def witnessZeroTM : Nat := 8
def witnessZeroTT : Nat := 0
def witnessZeroTP : Nat := 1

end Argon2CodeCert.BugInjection.M01_ParamsFloorBypass
