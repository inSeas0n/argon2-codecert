import Argon2CodeCert.Spec.SecuritySpec
import Argon2CodeCert.Spec.H0AndHPrime

namespace Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop

open Argon2CodeCert.Spec

/-- Mutant `H_0` serialization omitting length prefixes on `pwd` and `salt`, causing
    `("ab","cd") == ("abc","d")` collision. -/
def buggyEncodeH0Pair (pwd salt : List Nat) : List Nat :=
  pwd ++ salt

def cleanEncodeH0Pair (pwd salt : List Nat) : List Nat :=
  encodeH0Pair pwd salt

def witnessPwd1 : List Nat := sampleAb
def witnessSalt1 : List Nat := sampleCd
def witnessPwd2 : List Nat := sampleAbc
def witnessSalt2 : List Nat := sampleD

end Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop
