/-
  Argon2CodeCert.Spec.ParamsSegment — Tier-2 Executable Model of RFC 9106 Parameters & Segments
  Mirrors `argon2/src/params.rs` (`Params::new`, `segment_length`, `lane_length`, `block_count`).
-/

import Argon2CodeCert.Spec.SecuritySpec

namespace Argon2CodeCert.Spec

/-- Minimum salt length enforced by `argon2/src/lib.rs` (`MIN_SALT_LEN = 8`). -/
def ARGON2_MIN_SALT_LEN : Nat := 8

/-- Maximum associated data length enforced by `argon2/src/params.rs` (`MAX_DATA_LEN = 32`). -/
def ARGON2_MAX_DATA_LEN : Nat := 32

/-- Maximum key identifier length enforced by `argon2/src/params.rs` (`MAX_KEYID_LEN = 8`). -/
def ARGON2_MAX_KEYID_LEN : Nat := 8

/-- Concrete parameter validation status matching `argon2::Error`. -/
inductive ParamError where
  | ok
  | memoryTooLittle
  | memoryTooMuch
  | threadsTooFew
  | threadsTooMany
  | timeTooSmall
  | timeTooLarge
  | outputTooShort
  | outputTooLong
  deriving DecidableEq, Repr

/-- Detailed RFC 9106 parameter validator mirroring `Params::new` in `argon2/src/params.rs`. -/
def validateParamsErr (m t p tag : Nat) : ParamError :=
  if m < ARGON2_MIN_M_COST then .memoryTooLittle
  else if ARGON2_MAX_M_COST < m then .memoryTooMuch
  else if p < ARGON2_MIN_P_COST then .threadsTooFew
  else if ARGON2_MAX_P_COST < p then .threadsTooMany
  else if m < 8 * p then .memoryTooLittle
  else if t < ARGON2_MIN_T_COST then .timeTooSmall
  else if ARGON2_MAX_T_COST < t then .timeTooLarge
  else if tag < ARGON2_MIN_TAG_LEN then .outputTooShort
  else if ARGON2_MAX_TAG_LEN < tag then .outputTooLong
  else .ok

/-- Boolean RFC 9106 parameter validator (`validateParamsErr m t p tag == .ok`). -/
def validateParams (m t p tag : Nat) : Bool :=
  decide (validateParamsErr m t p tag = .ok)

/-- Auxiliary input bounds mirroring `verify_inputs`, `AssociatedData::new`, and `KeyId::new`. -/
def validateAuxInputs (pwdLen saltLen secretLen adLen keyIdLen : Nat) : Bool :=
  decide (
    pwdLen ≤ ARGON2_MAX_TAG_LEN ∧
    ARGON2_MIN_SALT_LEN ≤ saltLen ∧ saltLen ≤ ARGON2_MAX_TAG_LEN ∧
    secretLen ≤ ARGON2_MAX_TAG_LEN ∧
    adLen ≤ ARGON2_MAX_DATA_LEN ∧
    keyIdLen ≤ ARGON2_MAX_KEYID_LEN
  )

/-- RFC 9106 §3.1 segment length `sl = floor(m / (4 * p))`. -/
def segmentLength (m p : Nat) : Nat :=
  m / (ARGON2_SYNC_POINTS * p)

/-- Clamped segment length matching `Params::segment_length` in `argon2/src/params.rs`. -/
def segmentLengthClamped (m p : Nat) : Nat :=
  let memBlocks := if m < 2 * ARGON2_SYNC_POINTS * p then 2 * ARGON2_SYNC_POINTS * p else m
  memBlocks / (p * ARGON2_SYNC_POINTS)

/-- RFC 9106 §3.1 lane length `q = 4 * segment_length`. -/
def laneLength (m p : Nat) : Nat :=
  ARGON2_SYNC_POINTS * segmentLength m p

/-- RFC 9106 §3.1 effective memory block count `m' = p * q = 4 * p * floor(m / (4 * p))`. -/
def blockCount (m p : Nat) : Nat :=
  p * laneLength m p

end Argon2CodeCert.Spec
