import Argon2CodeCert.Spec.SecuritySpec
import Argon2CodeCert.Spec.AddressingMode

namespace Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass

open Argon2CodeCert.Spec

/-- Mutant `data_independent_addressing` dropping the Argon2id Pass-0 (`slice < 2`) branch. -/
def buggyDataIndependentAddressing (algId _pass _slice : Nat) : Bool :=
  decide (algId = 1)

def cleanDataIndependentAddressing (algId pass slice : Nat) : Bool :=
  dataIndependentAddressing algId pass slice

def witnessAlg : Nat := 2
def witnessPass : Nat := 0
def witnessSlice0 : Nat := 0
def witnessSlice1 : Nat := 1

end Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass
