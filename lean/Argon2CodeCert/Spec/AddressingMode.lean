/-
  Argon2CodeCert.Spec.AddressingMode — Tier-2 Executable Model of RFC 9106 Variants & Pass-0 Split
  Mirrors `argon2/src/algorithm.rs`, `argon2/src/version.rs`, and `data_independent_addressing`
  in `argon2/src/lib.rs`.
-/

import Argon2CodeCert.Spec.SecuritySpec

namespace Argon2CodeCert.Spec

open ConstellationCore.Protocol

/-- Argon2 algorithm variant (`argon2/src/algorithm.rs`). -/
inductive Argon2Alg where
  | argon2d
  | argon2i
  | argon2id
  deriving DecidableEq, Repr

/-- RFC 9106 numeric variant identifier (`0 = Argon2d`, `1 = Argon2i`, `2 = Argon2id`). -/
def algToNat : Argon2Alg → Nat
  | .argon2d => 0
  | .argon2i => 1
  | .argon2id => 2

/-- Canonical PHC algorithm identifier (`Algorithm::as_str` in `algorithm.rs`). -/
def algToName : Argon2Alg → String
  | .argon2d => "argon2d"
  | .argon2i => "argon2i"
  | .argon2id => "argon2id"

/-- Parse canonical PHC algorithm identifier (`Algorithm::from_str` in `algorithm.rs`). -/
def parseAlgName : String → Option Argon2Alg
  | "argon2d" => some .argon2d
  | "argon2i" => some .argon2i
  | "argon2id" => some .argon2id
  | _ => none

/-- Argon2 specification version (`argon2/src/version.rs`). -/
inductive Argon2Ver where
  | v0x10
  | v0x13
  deriving DecidableEq, Repr

/-- RFC 9106 numeric version identifier (`16 = 0x10`, `19 = 0x13`). -/
def verToNat : Argon2Ver → Nat
  | .v0x10 => 16
  | .v0x13 => 19

/-- Parse Argon2 version code (`Version::try_from` in `version.rs`). -/
def parseVerCode : Nat → Option Argon2Ver
  | 16 => some .v0x10
  | 19 => some .v0x13
  | _ => none

/-- Whether block update uses XOR (`V0x13` on `pass > 0`) vs overwrite (`V0x10` or `pass == 0`). -/
def xorOverwriteMode (ver pass : Nat) : Bool :=
  decide (ver = 19 ∧ 0 < pass)

/-- Exact addressing mode selector mirroring `argon2/src/lib.rs` lines 422-425:
    `alg == Argon2i || (alg == Argon2id && pass == 0 && slice < SYNC_POINTS / 2)`. -/
def dataIndependentAddressing (algId pass slice : Nat) : Bool :=
  decide (algId = 1 ∨ (algId = 2 ∧ pass = 0 ∧ slice < ARGON2_SYNC_POINTS / 2))

/-- Pass-0 first-half slice execution state for `TransSys` trace verification. -/
structure Pass0State where
  algId : Nat
  pass : Nat
  slice : Nat
  deriving DecidableEq, Repr

/-- `ConstellationCore.Protocol.TransSys` modeling Argon2id Pass-0 first-half execution (`slice 0 -> 1`). -/
def argon2idPass0Sys : TransSys Pass0State where
  init := fun s => s.algId = 2 ∧ s.pass = 0 ∧ s.slice = 0
  step := fun s s' =>
    s.algId = 2 ∧ s.pass = 0 ∧ s.slice = 0 ∧
    s'.algId = 2 ∧ s'.pass = 0 ∧ s'.slice = 1

/-- Observable side-channel addressing flag on `Pass0State`. -/
def pass0StateIndep (s : Pass0State) : Bool :=
  dataIndependentAddressing s.algId s.pass s.slice

end Argon2CodeCert.Spec
