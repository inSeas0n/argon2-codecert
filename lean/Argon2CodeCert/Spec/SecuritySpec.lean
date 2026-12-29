/-
  Argon2CodeCert.Spec.SecuritySpec — Tier-1 Normative Security Specification
  Pure-Init Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).

  Imports ONLY vendored `ConstellationCoreSingle` (zero project-owned Tier-2 imports),
  keeping both Stratum-1 LOC and transitive Tier-1 import closure strictly <= 5.0% ex-vendor.
-/

import Vendor.ConstellationCoreSingle

namespace Argon2CodeCert.Spec

open ConstellationCore.CryptoPrim
open ConstellationCore.Protocol

/-- RFC 9106 synchronization points per pass (`SL = 4`). -/
abbrev ARGON2_SYNC_POINTS : Nat := 4

/-- RFC 9106 minimum memory blocks (`8 * p_min = 8` KiB). -/
abbrev ARGON2_MIN_M_COST : Nat := 8

/-- RFC 9106 maximum memory blocks (`2^32 - 1`). -/
abbrev ARGON2_MAX_M_COST : Nat := 4294967295

/-- RFC 9106 minimum pass count (`t >= 1`). -/
abbrev ARGON2_MIN_T_COST : Nat := 1

/-- RFC 9106 maximum pass count (`2^32 - 1`). -/
abbrev ARGON2_MAX_T_COST : Nat := 4294967295

/-- RFC 9106 minimum lane count (`p >= 1`). -/
abbrev ARGON2_MIN_P_COST : Nat := 1

/-- RFC 9106 maximum lane count (`2^24 - 1`). -/
abbrev ARGON2_MAX_P_COST : Nat := 16777215

/-- RFC 9106 minimum output tag length in bytes (`T >= 4`). -/
abbrev ARGON2_MIN_TAG_LEN : Nat := 4

/-- RFC 9106 maximum output tag length in bytes (`2^32 - 1`). -/
abbrev ARGON2_MAX_TAG_LEN : Nat := 4294967295

/-- RFC 9106 §3.3 BLAKE2b single-call ceiling (`64` bytes). -/
abbrev ARGON2_HPRIME_SHORT_MAX : Nat := 64

/-- Tier-1 Spec 1 (`W92I-01`): RFC 9106 parameter floors (`m >= 8p`, `t >= 1`, `p >= 1`, `tag >= 4`)
    and exact segment/lane/memory alignment (`m' = 4*p*(m/(4*p))`, `q = 4*seg_len >= 8`). -/
def Rfc9106ParamsSegmentSpec
    (validateParams : Nat → Nat → Nat → Nat → Bool)
    (segLenFn laneLenFn blockCountFn : Nat → Nat → Nat) : Prop :=
  (∀ m t p tag, m < 8 * p → validateParams m t p tag = false) ∧
  (∀ m t p tag, t < ARGON2_MIN_T_COST → validateParams m t p tag = false) ∧
  (∀ m t p tag, p < ARGON2_MIN_P_COST → validateParams m t p tag = false) ∧
  (∀ m t p tag, ARGON2_MAX_P_COST < p → validateParams m t p tag = false) ∧
  (∀ m t p tag, tag < ARGON2_MIN_TAG_LEN → validateParams m t p tag = false) ∧
  (∀ m t p tag,
    8 * p ≤ m → m ≤ ARGON2_MAX_M_COST →
    ARGON2_MIN_T_COST ≤ t → t ≤ ARGON2_MAX_T_COST →
    ARGON2_MIN_P_COST ≤ p → p ≤ ARGON2_MAX_P_COST →
    ARGON2_MIN_TAG_LEN ≤ tag → tag ≤ ARGON2_MAX_TAG_LEN →
    validateParams m t p tag = true) ∧
  (∀ m p, ARGON2_MIN_P_COST ≤ p → 8 * p ≤ m →
    segLenFn m p = m / (4 * p) ∧
    2 ≤ segLenFn m p ∧
    laneLenFn m p = 4 * segLenFn m p ∧
    8 ≤ laneLenFn m p ∧
    blockCountFn m p = p * laneLenFn m p ∧
    blockCountFn m p ≤ m)

/-- Tier-1 Spec 2 (`W92I-02`): `H_0` length-prefixed serialization injectivity (preventing
    `("ab","cd") == ("abc","d")` collisions) and `H'` exact `<= 64 B` vs `> 64 B` output length `T`. -/
def H0AndHPrimeBindingSpec
    (encodeH0 : List Nat → List Nat → List Nat)
    (hPrimeLen : Nat → Option Nat)
    (hPrimeBlocks : Nat → Nat) : Prop :=
  (∀ p1 s1 p2 s2, encodeH0 p1 s1 = encodeH0 p2 s2 → p1 = p2 ∧ s1 = s2) ∧
  (hPrimeLen 0 = none) ∧
  (∀ tLen, ARGON2_MAX_TAG_LEN < tLen → hPrimeLen tLen = none) ∧
  (∀ tLen, 1 ≤ tLen → tLen ≤ ARGON2_HPRIME_SHORT_MAX →
    hPrimeLen tLen = some tLen ∧ hPrimeBlocks tLen = 1) ∧
  (∀ tLen, ARGON2_HPRIME_SHORT_MAX < tLen → tLen ≤ ARGON2_MAX_TAG_LEN →
    hPrimeLen tLen = some tLen ∧ 2 ≤ hPrimeBlocks tLen)

/-- Tier-1 Spec 3a (`W92I-03`): Argon2id Pass-0 (`pass == 0 && slice < 2`) data-independent
    side-channel addressing split vs Argon2d (`0`) and Argon2i (`1`) modes. -/
def Argon2idSideChannelSplitSpec (isDataIndep : Nat → Nat → Nat → Bool) : Prop :=
  (∀ pass slice, isDataIndep 0 pass slice = false) ∧
  (∀ pass slice, isDataIndep 1 pass slice = true) ∧
  (∀ slice, slice < 2 → isDataIndep 2 0 slice = true) ∧
  (∀ pass slice, (0 < pass ∨ 2 ≤ slice) → isDataIndep 2 pass slice = false)

/-- Tier-1 Spec 3b: Reachability preservation of Pass-0 data-independent mode via `TransSys`. -/
def Argon2idPass0TraceSafe {S : Type} (sys : TransSys S) (indepOf : S → Bool) : Prop :=
  ∀ s, Reachable sys s → indepOf s = true

/-- Tier-1 Spec 4 (`W92I-04`): Quadratic `(J_1, J_2)` RFC 9106 §3.4.2 reference-block mapping
    stays strictly within `[0, |W|)` with zero self-overwrite and strict parallel slice isolation. -/
def RefBlockWindowNoOverwriteSpec
    (refAreaFn : Nat → Nat → Nat → Nat → Bool → Nat)
    (mapQuadFn : Nat → Nat → Nat)
    (refLaneIdxFn : Nat → Nat → Nat → Nat → Bool → Nat → Nat) : Prop :=
  ∀ pass slice segLen block sameLane j1,
    2 ≤ segLen → slice < ARGON2_SYNC_POINTS → block < segLen →
    (pass = 0 → slice = 0 → 2 ≤ block ∧ sameLane = true) →
    j1 < POW32 →
    1 ≤ refAreaFn pass slice segLen block sameLane ∧
    mapQuadFn (refAreaFn pass slice segLen block sameLane) j1 <
      refAreaFn pass slice segLen block sameLane ∧
    refLaneIdxFn pass slice segLen block sameLane j1 < 4 * segLen ∧
    (sameLane = true → refLaneIdxFn pass slice segLen block true j1 ≠ slice * segLen + block) ∧
    (sameLane = false → refLaneIdxFn pass slice segLen block false j1 / segLen ≠ slice)

/-- Tier-1 Compositional Crown Specification binding all four RFC 9106 Argon2 security pillars. -/
def Argon2EndToEndSafe {S : Type}
    (validateParams : Nat → Nat → Nat → Nat → Bool)
    (segLenFn laneLenFn blockCountFn : Nat → Nat → Nat)
    (encodeH0 : List Nat → List Nat → List Nat)
    (hPrimeLen : Nat → Option Nat)
    (hPrimeBlocks : Nat → Nat)
    (isDataIndep : Nat → Nat → Nat → Bool)
    (pass0Sys : TransSys S)
    (indepOf : S → Bool)
    (refAreaFn : Nat → Nat → Nat → Nat → Bool → Nat)
    (mapQuadFn : Nat → Nat → Nat)
    (refLaneIdxFn : Nat → Nat → Nat → Nat → Bool → Nat → Nat) : Prop :=
  Rfc9106ParamsSegmentSpec validateParams segLenFn laneLenFn blockCountFn ∧
  H0AndHPrimeBindingSpec encodeH0 hPrimeLen hPrimeBlocks ∧
  Argon2idSideChannelSplitSpec isDataIndep ∧
  Argon2idPass0TraceSafe pass0Sys indepOf ∧
  RefBlockWindowNoOverwriteSpec refAreaFn mapQuadFn refLaneIdxFn

end Argon2CodeCert.Spec
