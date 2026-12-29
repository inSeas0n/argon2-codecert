/-
  Argon2CodeCert.Spec.VectorSchema — 160 Balanced Differential Parity Vectors (80 Accept, 80 Reject)
  Typed `VectorCat` and `Nat` length/subMode dispatch eliminates `String.beq` (`0 Classical.choice`, `0 Quot.sound`).
-/

import Argon2CodeCert.Spec.ParamsSegment
import Argon2CodeCert.Spec.H0AndHPrime
import Argon2CodeCert.Spec.AddressingMode
import Argon2CodeCert.Spec.RefBlockIndex

namespace Argon2CodeCert.Spec

/-- Finite golden-vector category tag (zero `String.beq` in proofs). -/
inductive VectorCat where
  | paramsSegment
  | h0HPrime
  | addressingMode
  | refWindow
  | rfc9106Kat
  deriving DecidableEq, Repr

/-- Canonical JSON category label for `EmitGoldenVectors.lean`. -/
def vectorCatLabel : VectorCat → String
  | .paramsSegment => "params_segment"
  | .h0HPrime => "h0_hprime"
  | .addressingMode => "addressing_mode"
  | .refWindow => "ref_window"
  | .rfc9106Kat => "rfc9106_kat"

/-- Differential golden parity vector shared between Lean 4.37.0 and live Rust `argon2`. -/
structure Argon2Vector where
  id : String
  cat : VectorCat
  subMode : Nat
  description : String
  alg : Nat
  ver : Nat
  mCost : Nat
  tCost : Nat
  pCost : Nat
  tagLen : Nat
  pwd : String
  pwdLen : Nat
  salt : String
  saltLen : Nat
  secret : String
  secretLen : Nat
  ad : String
  adLen : Nat
  passIdx : Nat
  sliceIdx : Nat
  blockIdx : Nat
  sameLane : Bool
  j1 : Nat
  j2 : Nat
  memBlocksProvided : Nat
  expectedHex : String
  expectedBlockCount : Nat
  expectedAccept : Bool
  deriving Repr

/-- Tier-2 Lean executable acceptance oracle dispatching purely on typed `VectorCat`/`Nat`/`Bool`. -/
def evalVector (v : Argon2Vector) : Bool :=
  match v.cat with
  | .paramsSegment =>
    validateParams v.mCost v.tCost v.pCost v.tagLen &&
      decide (blockCount v.mCost v.pCost = v.expectedBlockCount)
  | .h0HPrime =>
    match v.subMode with
    | 1 =>
      validateParams v.mCost v.tCost v.pCost v.tagLen &&
        validateAuxInputs v.pwdLen v.saltLen 0 0 0 &&
        validateAuxInputs (v.pwdLen + 1) (v.saltLen - 1) 0 0 0 &&
        decide (encodeH0Pair sampleAb sampleCd ≠ encodeH0Pair sampleAbc sampleD)
    | 2 =>
      validateParams v.mCost v.tCost v.pCost v.tagLen &&
        validateAuxInputs v.pwdLen v.saltLen 0 0 v.adLen
    | _ =>
      validateParams v.mCost v.tCost v.pCost v.tagLen &&
        validateAuxInputs v.pwdLen v.saltLen v.secretLen v.adLen 0 &&
        decide (hPrimeTotalLen v.tagLen = some v.tagLen)
  | .addressingMode =>
    let algOk := decide (v.alg ≤ 2)
    let verOk := (parseVerCode v.ver).isSome
    let modeMatches :=
      dataIndependentAddressing v.alg v.passIdx v.sliceIdx ==
        decide (v.alg = 1 ∨ (v.alg = 2 ∧ v.passIdx = 0 ∧ v.sliceIdx < 2))
    algOk && verOk && modeMatches && validateParams v.mCost v.tCost v.pCost v.tagLen
  | .refWindow =>
    let pOk := validateParams v.mCost v.tCost v.pCost v.tagLen
    let seg := segmentLength v.mCost v.pCost
    let bc := blockCount v.mCost v.pCost
    let memOk := decide (bc ≤ v.memBlocksProvided)
    let rIdx := refLaneIndex v.passIdx v.sliceIdx seg v.blockIdx v.sameLane v.j1
    let gIdx := refGlobalIndex v.pCost v.passIdx v.sliceIdx 0 seg v.blockIdx v.j1 v.j2
    let winOk :=
      decide (2 ≤ seg ∧ v.sliceIdx < 4 ∧ v.blockIdx < seg ∧ rIdx < 4 * seg) &&
        segmentIsolationOk v.pCost 0 v.sliceIdx seg gIdx
    pOk && memOk && winOk
  | .rfc9106Kat =>
    let verOk := (parseVerCode v.ver).isSome
    let algOk := decide (v.alg ≤ 2)
    let pOk := validateParams v.mCost v.tCost v.pCost v.tagLen
    let saltOk := decide (ARGON2_MIN_SALT_LEN ≤ v.saltLen)
    let adOk := decide (v.adLen ≤ ARGON2_MAX_DATA_LEN)
    let modeOk := decide (v.subMode < 6)
    verOk && algOk && pOk && saltOk && adOk && modeOk

/-- Category 1: `params_segment` (32 vectors: 16 accept, 16 reject). -/
def paramsSegmentVectors : List Argon2Vector :=
  [ -- 16 Accept
    { id := "PS-01", cat := .paramsSegment, subMode := 0, description := "Minimal RFC 9106 valid params (m=8, t=1, p=1, tag=4)",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 4,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "PS-02", cat := .paramsSegment, subMode := 0, description := "Minimal tag=32 with m=8, t=1, p=1",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "PS-03", cat := .paramsSegment, subMode := 0, description := "Non-multiple m=11 floors m' to 8 for p=1",
      alg := 2, ver := 19, mCost := 11, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "PS-04", cat := .paramsSegment, subMode := 0, description := "Exact multiple m=12 gives m'=12 for p=1",
      alg := 2, ver := 19, mCost := 12, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 12, expectedHex := "", expectedBlockCount := 12, expectedAccept := true }
  , { id := "PS-05", cat := .paramsSegment, subMode := 0, description := "Two lanes minimal m=16, p=2 gives m'=16",
      alg := 2, ver := 19, mCost := 16, tCost := 1, pCost := 2, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "PS-06", cat := .paramsSegment, subMode := 0, description := "Two lanes m=23 floors m' to 16 (2*4*2)",
      alg := 2, ver := 19, mCost := 23, tCost := 2, pCost := 2, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "PS-07", cat := .paramsSegment, subMode := 0, description := "Two lanes m=24 gives m'=24 (seg_len=3)",
      alg := 2, ver := 19, mCost := 24, tCost := 2, pCost := 2, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 24, expectedHex := "", expectedBlockCount := 24, expectedAccept := true }
  , { id := "PS-08", cat := .paramsSegment, subMode := 0, description := "Three lanes minimal m=24, p=3 gives m'=24",
      alg := 2, ver := 19, mCost := 24, tCost := 1, pCost := 3, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 24, expectedHex := "", expectedBlockCount := 24, expectedAccept := true }
  , { id := "PS-09", cat := .paramsSegment, subMode := 0, description := "Three lanes m=35 floors m' to 24 (12*2)",
      alg := 2, ver := 19, mCost := 35, tCost := 1, pCost := 3, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 24, expectedHex := "", expectedBlockCount := 24, expectedAccept := true }
  , { id := "PS-10", cat := .paramsSegment, subMode := 0, description := "Four lanes RFC KAT m=32, t=3, p=4 gives m'=32",
      alg := 2, ver := 19, mCost := 32, tCost := 3, pCost := 4, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "", expectedBlockCount := 32, expectedAccept := true }
  , { id := "PS-11", cat := .paramsSegment, subMode := 0, description := "Four lanes m=47 floors m' to 32 (16*2)",
      alg := 2, ver := 19, mCost := 47, tCost := 1, pCost := 4, tagLen := 16,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "", expectedBlockCount := 32, expectedAccept := true }
  , { id := "PS-12", cat := .paramsSegment, subMode := 0, description := "Four lanes m=48 gives m'=48 (seg_len=3)",
      alg := 2, ver := 19, mCost := 48, tCost := 1, pCost := 4, tagLen := 64,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 48, expectedHex := "", expectedBlockCount := 48, expectedAccept := true }
  , { id := "PS-13", cat := .paramsSegment, subMode := 0, description := "Eight lanes m=64, p=8 gives m'=64",
      alg := 2, ver := 19, mCost := 64, tCost := 1, pCost := 8, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 64, expectedHex := "", expectedBlockCount := 64, expectedAccept := true }
  , { id := "PS-14", cat := .paramsSegment, subMode := 0, description := "OWASP-scale default m=19456, t=2, p=1 gives m'=19456",
      alg := 2, ver := 19, mCost := 19456, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 19456, expectedHex := "", expectedBlockCount := 19456, expectedAccept := true }
  , { id := "PS-15", cat := .paramsSegment, subMode := 0, description := "Max p=16777215 with exact 8*p=134217720 valid params",
      alg := 2, ver := 19, mCost := 134217720, tCost := 1, pCost := 16777215, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 134217720, expectedHex := "", expectedBlockCount := 134217720, expectedAccept := true }
  , { id := "PS-16", cat := .paramsSegment, subMode := 0, description := "Max u32 m=4294967295, t=4294967295, p=1, tag=4294967295",
      alg := 2, ver := 19, mCost := 4294967295, tCost := 4294967295, pCost := 1, tagLen := 4294967295,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 4294967292, expectedHex := "", expectedBlockCount := 4294967292, expectedAccept := true }
  -- 16 Reject
  , { id := "PS-17", cat := .paramsSegment, subMode := 0, description := "Reject m=0 < MIN_M_COST",
      alg := 2, ver := 19, mCost := 0, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 0, expectedAccept := false }
  , { id := "PS-18", cat := .paramsSegment, subMode := 0, description := "Reject m=7 < MIN_M_COST=8",
      alg := 2, ver := 19, mCost := 7, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 0, expectedAccept := false }
  , { id := "PS-19", cat := .paramsSegment, subMode := 0, description := "Reject m=8 < 8*p=16 for p=2",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 2, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 0, expectedAccept := false }
  , { id := "PS-20", cat := .paramsSegment, subMode := 0, description := "Reject m=15 < 8*p=16 for p=2",
      alg := 2, ver := 19, mCost := 15, tCost := 1, pCost := 2, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 0, expectedAccept := false }
  , { id := "PS-21", cat := .paramsSegment, subMode := 0, description := "Reject m=23 < 8*p=24 for p=3",
      alg := 2, ver := 19, mCost := 23, tCost := 1, pCost := 3, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 0, expectedAccept := false }
  , { id := "PS-22", cat := .paramsSegment, subMode := 0, description := "Reject m=31 < 8*p=32 for p=4",
      alg := 2, ver := 19, mCost := 31, tCost := 1, pCost := 4, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 0, expectedAccept := false }
  , { id := "PS-23", cat := .paramsSegment, subMode := 0, description := "Reject m=63 < 8*p=64 for p=8",
      alg := 2, ver := 19, mCost := 63, tCost := 1, pCost := 8, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 0, expectedAccept := false }
  , { id := "PS-24", cat := .paramsSegment, subMode := 0, description := "Reject t=0 < MIN_T_COST=1",
      alg := 2, ver := 19, mCost := 16, tCost := 0, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 0, expectedAccept := false }
  , { id := "PS-25", cat := .paramsSegment, subMode := 0, description := "Reject t=0 with p=4, m=64",
      alg := 2, ver := 19, mCost := 64, tCost := 0, pCost := 4, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 0, expectedAccept := false }
  , { id := "PS-26", cat := .paramsSegment, subMode := 0, description := "Reject p=0 < MIN_P_COST=1",
      alg := 2, ver := 19, mCost := 16, tCost := 1, pCost := 0, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 0, expectedAccept := false }
  , { id := "PS-27", cat := .paramsSegment, subMode := 0, description := "Reject p=16777216 > MAX_P_COST=0xFFFFFF",
      alg := 2, ver := 19, mCost := 134217728, tCost := 1, pCost := 16777216, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 0, expectedAccept := false }
  , { id := "PS-28", cat := .paramsSegment, subMode := 0, description := "Reject p=33554432 > MAX_P_COST",
      alg := 2, ver := 19, mCost := 268435456, tCost := 1, pCost := 33554432, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 0, expectedAccept := false }
  , { id := "PS-29", cat := .paramsSegment, subMode := 0, description := "Reject tag=0 < MIN_OUTPUT_LEN=4",
      alg := 2, ver := 19, mCost := 16, tCost := 1, pCost := 1, tagLen := 0,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 0, expectedAccept := false }
  , { id := "PS-30", cat := .paramsSegment, subMode := 0, description := "Reject tag=1 < MIN_OUTPUT_LEN=4",
      alg := 2, ver := 19, mCost := 16, tCost := 1, pCost := 1, tagLen := 1,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 0, expectedAccept := false }
  , { id := "PS-31", cat := .paramsSegment, subMode := 0, description := "Reject tag=3 < MIN_OUTPUT_LEN=4",
      alg := 2, ver := 19, mCost := 16, tCost := 1, pCost := 1, tagLen := 3,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 0, expectedAccept := false }
  , { id := "PS-32", cat := .paramsSegment, subMode := 0, description := "Reject tag=4294967296 > MAX_OUTPUT_LEN=0xFFFFFFFF",
      alg := 2, ver := 19, mCost := 16, tCost := 1, pCost := 1, tagLen := 4294967296,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 0, expectedAccept := false }
  ]

/-- Category 2: `h0_hprime` (32 vectors: 16 accept, 16 reject). -/
def h0HPrimeVectors : List Argon2Vector :=
  [ -- 16 Accept
    { id := "HP-01", cat := .h0HPrime, subMode := 1, description := "H_0 domain split: (ab, cdefghijkl) != (abc, defghijkl)",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "ab", pwdLen := 2, salt := "cdefghijkl", saltLen := 10, secret := "PAIR_SPLIT", secretLen := 10, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "HP-02", cat := .h0HPrime, subMode := 1, description := "H_0 domain split: empty pwd vs 1-byte pwd shift",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "", pwdLen := 0, salt := "0123456789", saltLen := 10, secret := "PAIR_SPLIT", secretLen := 10, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "HP-03", cat := .h0HPrime, subMode := 1, description := "H_0 domain split: Argon2i boundary shift non-collision",
      alg := 1, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "alpha", pwdLen := 5, salt := "beta_gamma_01", saltLen := 13, secret := "PAIR_SPLIT", secretLen := 10, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "HP-04", cat := .h0HPrime, subMode := 1, description := "H_0 domain split: Argon2d boundary shift non-collision",
      alg := 0, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "xyz", pwdLen := 3, salt := "1234567890", saltLen := 10, secret := "PAIR_SPLIT", secretLen := 10, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "HP-05", cat := .h0HPrime, subMode := 0, description := "H' short path min tag T=4 bytes",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 4,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "HP-06", cat := .h0HPrime, subMode := 0, description := "H' short path T=16 bytes",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 16,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "HP-07", cat := .h0HPrime, subMode := 0, description := "H' short path T=32 bytes",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "HP-08", cat := .h0HPrime, subMode := 0, description := "H' short path boundary T=64 bytes (single BLAKE2b-512)",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 64,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "HP-09", cat := .h0HPrime, subMode := 0, description := "H' long path boundary T=65 bytes (32 + 33)",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 65,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "HP-10", cat := .h0HPrime, subMode := 0, description := "H' long path T=96 bytes (32 + 64)",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 96,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "HP-11", cat := .h0HPrime, subMode := 0, description := "H' long path T=97 bytes (32 + 32 + 33)",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 97,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "HP-12", cat := .h0HPrime, subMode := 0, description := "H' long path T=128 bytes",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 128,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "HP-13", cat := .h0HPrime, subMode := 0, description := "H' long path full-block T=1024 bytes (30*32 + 64)",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 1024,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "HP-14", cat := .h0HPrime, subMode := 0, description := "H_0 with secret key and max 32-byte AD",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "pepper_key", secretLen := 10, ad := "0123456789abcdef0123456789abcdef", adLen := 32,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "HP-15", cat := .h0HPrime, subMode := 0, description := "H_0 with empty password and 8-byte min salt",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "", pwdLen := 0, salt := "12345678", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "HP-16", cat := .h0HPrime, subMode := 2, description := "KeyId exact max length 8 bytes accepted",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "KEYID_TEST", secretLen := 10, ad := "12345678", adLen := 8,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  -- 16 Reject
  , { id := "HP-17", cat := .h0HPrime, subMode := 0, description := "Reject empty salt (len=0 < MIN_SALT_LEN=8)",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "", saltLen := 0, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "HP-18", cat := .h0HPrime, subMode := 0, description := "Reject 1-byte salt",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "a", saltLen := 1, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "HP-19", cat := .h0HPrime, subMode := 0, description := "Reject 4-byte salt",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "salt", saltLen := 4, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "HP-20", cat := .h0HPrime, subMode := 0, description := "Reject 7-byte salt (boundary MIN_SALT_LEN - 1)",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "weesalt", saltLen := 7, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "HP-21", cat := .h0HPrime, subMode := 0, description := "Reject empty output buffer T=0",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 0,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "HP-22", cat := .h0HPrime, subMode := 0, description := "Reject output buffer T=1 < 4",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 1,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "HP-23", cat := .h0HPrime, subMode := 0, description := "Reject output buffer T=2 < 4",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 2,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "HP-24", cat := .h0HPrime, subMode := 0, description := "Reject output buffer T=3 < 4",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 3,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "HP-25", cat := .h0HPrime, subMode := 0, description := "Reject AD len=33 > MAX_DATA_LEN=32",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "0123456789abcdef0123456789abcdefX", adLen := 33,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "HP-26", cat := .h0HPrime, subMode := 0, description := "Reject AD len=40 > MAX_DATA_LEN=32",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "0123456789abcdef0123456789abcdef01234567", adLen := 40,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "HP-27", cat := .h0HPrime, subMode := 2, description := "Reject KeyId len=9 > MAX_KEYID_LEN=8",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "KEYID_TEST", secretLen := 10, ad := "123456789", adLen := 9,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "HP-28", cat := .h0HPrime, subMode := 2, description := "Reject KeyId len=16 > MAX_KEYID_LEN=8",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "KEYID_TEST", secretLen := 10, ad := "0123456789abcdef", adLen := 16,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "HP-29", cat := .h0HPrime, subMode := 0, description := "Reject 5-byte salt with Argon2i",
      alg := 1, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "12345", saltLen := 5, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "HP-30", cat := .h0HPrime, subMode := 0, description := "Reject 6-byte salt with Argon2d",
      alg := 0, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "123456", saltLen := 6, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "HP-31", cat := .h0HPrime, subMode := 0, description := "Reject 7-byte salt with V0x10",
      alg := 2, ver := 16, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "1234567", saltLen := 7, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "HP-32", cat := .h0HPrime, subMode := 1, description := "Reject PAIR_SPLIT when shifted salt drops below 8 bytes",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "ab", pwdLen := 2, salt := "12345678", saltLen := 8, secret := "PAIR_SPLIT", secretLen := 10, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  ]

/-- Category 3: `addressing_mode` (32 vectors: 16 accept, 16 reject). -/
def addressingModeVectors : List Argon2Vector :=
  [ -- 16 Accept
    { id := "AM-01", cat := .addressingMode, subMode := 0, description := "Argon2id V0x13 Pass 0 Slice 0 (data-independent)",
      alg := 2, ver := 19, mCost := 16, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "AM-02", cat := .addressingMode, subMode := 0, description := "Argon2id V0x13 Pass 0 Slice 1 (data-independent)",
      alg := 2, ver := 19, mCost := 16, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "AM-03", cat := .addressingMode, subMode := 0, description := "Argon2id V0x13 Pass 0 Slice 2 (data-dependent transition)",
      alg := 2, ver := 19, mCost := 16, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 2, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "AM-04", cat := .addressingMode, subMode := 0, description := "Argon2id V0x13 Pass 0 Slice 3 (data-dependent)",
      alg := 2, ver := 19, mCost := 16, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 3, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "AM-05", cat := .addressingMode, subMode := 0, description := "Argon2id V0x13 Pass 1 Slice 0 (data-dependent XOR)",
      alg := 2, ver := 19, mCost := 16, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 1, sliceIdx := 0, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "AM-06", cat := .addressingMode, subMode := 0, description := "Argon2id V0x10 Pass 0 Slice 0 (legacy overwrite)",
      alg := 2, ver := 16, mCost := 16, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "AM-07", cat := .addressingMode, subMode := 0, description := "Argon2i V0x13 Pass 0 Slice 0 (always data-independent)",
      alg := 1, ver := 19, mCost := 16, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "argon2i", pwdLen := 7, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "AM-08", cat := .addressingMode, subMode := 0, description := "Argon2i V0x13 Pass 1 Slice 3 (always data-independent)",
      alg := 1, ver := 19, mCost := 16, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "argon2i", pwdLen := 7, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 1, sliceIdx := 3, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "AM-09", cat := .addressingMode, subMode := 0, description := "Argon2i V0x10 Pass 0 Slice 2 (always data-independent)",
      alg := 1, ver := 16, mCost := 16, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "argon2i", pwdLen := 7, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 2, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "AM-10", cat := .addressingMode, subMode := 0, description := "Argon2d V0x13 Pass 0 Slice 0 (always data-dependent)",
      alg := 0, ver := 19, mCost := 16, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "argon2d", pwdLen := 7, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "AM-11", cat := .addressingMode, subMode := 0, description := "Argon2d V0x13 Pass 2 Slice 1 (always data-dependent)",
      alg := 0, ver := 19, mCost := 16, tCost := 3, pCost := 1, tagLen := 32,
      pwd := "argon2d", pwdLen := 7, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 2, sliceIdx := 1, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "AM-12", cat := .addressingMode, subMode := 0, description := "Argon2d V0x10 Pass 1 Slice 0 (always data-dependent)",
      alg := 0, ver := 16, mCost := 16, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "argon2d", pwdLen := 7, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 1, sliceIdx := 0, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "AM-13", cat := .addressingMode, subMode := 3, description := "Cross-variant separation: Argon2id != Argon2d & Argon2i (m=8)",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "CROSS_VARIANT", secretLen := 13, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "AM-14", cat := .addressingMode, subMode := 3, description := "Cross-variant separation: Argon2id != Argon2d & Argon2i (m=32, p=4)",
      alg := 2, ver := 19, mCost := 32, tCost := 2, pCost := 4, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "CROSS_VARIANT", secretLen := 13, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "", expectedBlockCount := 32, expectedAccept := true }
  , { id := "AM-15", cat := .addressingMode, subMode := 4, description := "Version XOR distinction: V0x10 != V0x13 at t=2 (Argon2id)",
      alg := 2, ver := 19, mCost := 16, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "VER_DIFF", secretLen := 8, ad := "", adLen := 0,
      passIdx := 1, sliceIdx := 0, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "AM-16", cat := .addressingMode, subMode := 4, description := "Version XOR distinction: V0x10 != V0x13 at t=2 (Argon2i)",
      alg := 1, ver := 19, mCost := 16, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "argon2i", pwdLen := 7, salt := "somesalt", saltLen := 8, secret := "VER_DIFF", secretLen := 8, ad := "", adLen := 0,
      passIdx := 1, sliceIdx := 0, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  -- 16 Reject
  , { id := "AM-17", cat := .addressingMode, subMode := 0, description := "Reject invalid algorithm string 'argon2'",
      alg := 99, ver := 19, mCost := 16, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "argon2", pwdLen := 6, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "AM-18", cat := .addressingMode, subMode := 0, description := "Reject invalid algorithm string 'argon2x'",
      alg := 99, ver := 19, mCost := 16, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "argon2x", pwdLen := 7, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "AM-19", cat := .addressingMode, subMode := 0, description := "Reject uppercase algorithm string 'ARGON2ID'",
      alg := 99, ver := 19, mCost := 16, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "ARGON2ID", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "AM-20", cat := .addressingMode, subMode := 0, description := "Reject empty algorithm string ''",
      alg := 99, ver := 19, mCost := 16, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "", pwdLen := 0, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "AM-21", cat := .addressingMode, subMode := 0, description := "Reject trailing-space algorithm string 'argon2id '",
      alg := 99, ver := 19, mCost := 16, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "argon2id ", pwdLen := 9, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "AM-22", cat := .addressingMode, subMode := 0, description := "Reject transposed algorithm string 'argon2di'",
      alg := 99, ver := 19, mCost := 16, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "argon2di", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "AM-23", cat := .addressingMode, subMode := 0, description := "Reject unrelated KDF name 'scrypt'",
      alg := 99, ver := 19, mCost := 16, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "scrypt", pwdLen := 6, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "AM-24", cat := .addressingMode, subMode := 0, description := "Reject unrelated KDF name 'pbkdf2'",
      alg := 99, ver := 19, mCost := 16, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "pbkdf2", pwdLen := 6, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "AM-25", cat := .addressingMode, subMode := 0, description := "Reject invalid version 0",
      alg := 2, ver := 0, mCost := 16, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "AM-26", cat := .addressingMode, subMode := 0, description := "Reject invalid version 1",
      alg := 2, ver := 1, mCost := 16, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "AM-27", cat := .addressingMode, subMode := 0, description := "Reject invalid version 15 (0x0F)",
      alg := 2, ver := 15, mCost := 16, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "AM-28", cat := .addressingMode, subMode := 0, description := "Reject invalid version 17 (0x11)",
      alg := 2, ver := 17, mCost := 16, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "AM-29", cat := .addressingMode, subMode := 0, description := "Reject invalid version 18 (0x12)",
      alg := 2, ver := 18, mCost := 16, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "AM-30", cat := .addressingMode, subMode := 0, description := "Reject invalid version 20 (0x14)",
      alg := 2, ver := 20, mCost := 16, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "AM-31", cat := .addressingMode, subMode := 0, description := "Reject invalid version 42",
      alg := 2, ver := 42, mCost := 16, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "AM-32", cat := .addressingMode, subMode := 0, description := "Reject invalid version 255",
      alg := 2, ver := 255, mCost := 16, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "argon2id", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  ]

/-- Category 4: `ref_window` (32 vectors: 16 accept, 16 reject). -/
def refWindowVectors : List Argon2Vector :=
  [ -- 16 Accept
    { id := "RW-01", cat := .refWindow, subMode := 0, description := "Exact buffer m'=8, p=1, t=1, j1=0",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "RW-02", cat := .refWindow, subMode := 0, description := "Exact buffer m'=8, p=1, t=2, j1=0xFFFFFFFF",
      alg := 2, ver := 19, mCost := 8, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 1, sliceIdx := 0, blockIdx := 1, sameLane := true, j1 := 4294967295, j2 := 0,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "RW-03", cat := .refWindow, subMode := 0, description := "Oversized buffer 16 >= m'=8, p=1, t=1",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 2, blockIdx := 1, sameLane := true, j1 := 65536, j2 := 0,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 8, expectedAccept := true }
  , { id := "RW-04", cat := .refWindow, subMode := 0, description := "Exact buffer m'=12, p=1, t=1, pass0 slice0 block2",
      alg := 2, ver := 19, mCost := 12, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 123456789, j2 := 0,
      memBlocksProvided := 12, expectedHex := "", expectedBlockCount := 12, expectedAccept := true }
  , { id := "RW-05", cat := .refWindow, subMode := 0, description := "Two lanes m'=16, p=2, t=1 cross-lane slice 1",
      alg := 2, ver := 19, mCost := 16, tCost := 1, pCost := 2, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 1, sameLane := false, j1 := 0, j2 := 1,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "RW-06", cat := .refWindow, subMode := 0, description := "Two lanes m'=16, p=2, t=2 cross-lane pass 1 slice 2",
      alg := 2, ver := 19, mCost := 16, tCost := 2, pCost := 2, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 1, sliceIdx := 2, blockIdx := 0, sameLane := false, j1 := 2147483648, j2 := 1,
      memBlocksProvided := 16, expectedHex := "", expectedBlockCount := 16, expectedAccept := true }
  , { id := "RW-07", cat := .refWindow, subMode := 0, description := "Two lanes m'=24, p=2, t=2, same-lane pass 1 slice 3",
      alg := 1, ver := 19, mCost := 24, tCost := 2, pCost := 2, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 1, sliceIdx := 3, blockIdx := 2, sameLane := true, j1 := 3000000000, j2 := 0,
      memBlocksProvided := 24, expectedHex := "", expectedBlockCount := 24, expectedAccept := true }
  , { id := "RW-08", cat := .refWindow, subMode := 0, description := "Three lanes m'=24, p=3, t=2 cross-lane slice 3",
      alg := 0, ver := 19, mCost := 24, tCost := 2, pCost := 3, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 1, sliceIdx := 3, blockIdx := 1, sameLane := false, j1 := 4000000000, j2 := 2,
      memBlocksProvided := 24, expectedHex := "", expectedBlockCount := 24, expectedAccept := true }
  , { id := "RW-09", cat := .refWindow, subMode := 0, description := "Three lanes m'=36, p=3, t=1, m=40 floors to m'=36",
      alg := 2, ver := 19, mCost := 40, tCost := 1, pCost := 3, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 2, blockIdx := 2, sameLane := false, j1 := 1000000, j2 := 1,
      memBlocksProvided := 36, expectedHex := "", expectedBlockCount := 36, expectedAccept := true }
  , { id := "RW-10", cat := .refWindow, subMode := 0, description := "Four lanes m'=32, p=4, t=3 cross-lane pass 2 slice 0",
      alg := 2, ver := 19, mCost := 32, tCost := 3, pCost := 4, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 2, sliceIdx := 0, blockIdx := 0, sameLane := false, j1 := 4294967295, j2 := 3,
      memBlocksProvided := 32, expectedHex := "", expectedBlockCount := 32, expectedAccept := true }
  , { id := "RW-11", cat := .refWindow, subMode := 0, description := "Four lanes m'=48, p=4, t=2 same-lane pass 1 slice 1",
      alg := 2, ver := 19, mCost := 48, tCost := 2, pCost := 4, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 1, sliceIdx := 1, blockIdx := 2, sameLane := true, j1 := 987654321, j2 := 0,
      memBlocksProvided := 48, expectedHex := "", expectedBlockCount := 48, expectedAccept := true }
  , { id := "RW-12", cat := .refWindow, subMode := 0, description := "Four lanes m'=64, p=4, t=2 cross-lane pass 0 slice 3",
      alg := 1, ver := 19, mCost := 64, tCost := 2, pCost := 4, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 3, blockIdx := 3, sameLane := false, j1 := 16777215, j2 := 2,
      memBlocksProvided := 64, expectedHex := "", expectedBlockCount := 64, expectedAccept := true }
  , { id := "RW-13", cat := .refWindow, subMode := 0, description := "Eight lanes m'=64, p=8, t=2 cross-lane pass 1 slice 1",
      alg := 2, ver := 19, mCost := 64, tCost := 2, pCost := 8, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 1, sliceIdx := 1, blockIdx := 0, sameLane := false, j1 := 0, j2 := 7,
      memBlocksProvided := 64, expectedHex := "", expectedBlockCount := 64, expectedAccept := true }
  , { id := "RW-14", cat := .refWindow, subMode := 0, description := "Eight lanes m'=96, p=8, t=1 same-lane pass 0 slice 0 block 2",
      alg := 0, ver := 19, mCost := 96, tCost := 1, pCost := 8, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 4294967295, j2 := 0,
      memBlocksProvided := 96, expectedHex := "", expectedBlockCount := 96, expectedAccept := true }
  , { id := "RW-15", cat := .refWindow, subMode := 0, description := "V0x10 four lanes m'=32, p=4, t=2 cross-lane",
      alg := 2, ver := 16, mCost := 32, tCost := 2, pCost := 4, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 1, sliceIdx := 2, blockIdx := 1, sameLane := false, j1 := 2000000000, j2 := 1,
      memBlocksProvided := 32, expectedHex := "", expectedBlockCount := 32, expectedAccept := true }
  , { id := "RW-16", cat := .refWindow, subMode := 0, description := "Single lane m'=64, p=1, t=4 pass 3 slice 3 block 15",
      alg := 2, ver := 19, mCost := 64, tCost := 4, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 3, sliceIdx := 3, blockIdx := 15, sameLane := true, j1 := 3210987654, j2 := 0,
      memBlocksProvided := 64, expectedHex := "", expectedBlockCount := 64, expectedAccept := true }
  -- 16 Reject (insufficient memory blocks passed to hash_password_into_with_memory)
  , { id := "RW-17", cat := .refWindow, subMode := 0, description := "Reject 0 blocks provided for m'=8",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "RW-18", cat := .refWindow, subMode := 0, description := "Reject 1 block provided for m'=8",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 1, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "RW-19", cat := .refWindow, subMode := 0, description := "Reject 7 blocks provided for m'=8 (off-by-one)",
      alg := 2, ver := 19, mCost := 8, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 7, expectedHex := "", expectedBlockCount := 8, expectedAccept := false }
  , { id := "RW-20", cat := .refWindow, subMode := 0, description := "Reject 11 blocks provided for m'=12 (off-by-one)",
      alg := 2, ver := 19, mCost := 12, tCost := 1, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 11, expectedHex := "", expectedBlockCount := 12, expectedAccept := false }
  , { id := "RW-21", cat := .refWindow, subMode := 0, description := "Reject 8 blocks provided for p=2, m'=16",
      alg := 2, ver := 19, mCost := 16, tCost := 1, pCost := 2, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := false, j1 := 0, j2 := 1,
      memBlocksProvided := 8, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "RW-22", cat := .refWindow, subMode := 0, description := "Reject 15 blocks provided for p=2, m'=16 (off-by-one)",
      alg := 2, ver := 19, mCost := 16, tCost := 1, pCost := 2, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := false, j1 := 0, j2 := 1,
      memBlocksProvided := 15, expectedHex := "", expectedBlockCount := 16, expectedAccept := false }
  , { id := "RW-23", cat := .refWindow, subMode := 0, description := "Reject 23 blocks provided for p=2, m'=24",
      alg := 1, ver := 19, mCost := 24, tCost := 1, pCost := 2, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := false, j1 := 0, j2 := 1,
      memBlocksProvided := 23, expectedHex := "", expectedBlockCount := 24, expectedAccept := false }
  , { id := "RW-24", cat := .refWindow, subMode := 0, description := "Reject 23 blocks provided for p=3, m'=24",
      alg := 0, ver := 19, mCost := 24, tCost := 1, pCost := 3, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := false, j1 := 0, j2 := 2,
      memBlocksProvided := 23, expectedHex := "", expectedBlockCount := 24, expectedAccept := false }
  , { id := "RW-25", cat := .refWindow, subMode := 0, description := "Reject 35 blocks provided for p=3, m'=36",
      alg := 2, ver := 19, mCost := 40, tCost := 1, pCost := 3, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := false, j1 := 0, j2 := 1,
      memBlocksProvided := 35, expectedHex := "", expectedBlockCount := 36, expectedAccept := false }
  , { id := "RW-26", cat := .refWindow, subMode := 0, description := "Reject 31 blocks provided for p=4, m'=32",
      alg := 2, ver := 19, mCost := 32, tCost := 1, pCost := 4, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := false, j1 := 0, j2 := 3,
      memBlocksProvided := 31, expectedHex := "", expectedBlockCount := 32, expectedAccept := false }
  , { id := "RW-27", cat := .refWindow, subMode := 0, description := "Reject 47 blocks provided for p=4, m'=48",
      alg := 2, ver := 19, mCost := 48, tCost := 1, pCost := 4, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := false, j1 := 0, j2 := 2,
      memBlocksProvided := 47, expectedHex := "", expectedBlockCount := 48, expectedAccept := false }
  , { id := "RW-28", cat := .refWindow, subMode := 0, description := "Reject 63 blocks provided for p=4, m'=64",
      alg := 1, ver := 19, mCost := 64, tCost := 1, pCost := 4, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := false, j1 := 0, j2 := 1,
      memBlocksProvided := 63, expectedHex := "", expectedBlockCount := 64, expectedAccept := false }
  , { id := "RW-29", cat := .refWindow, subMode := 0, description := "Reject 63 blocks provided for p=8, m'=64",
      alg := 2, ver := 19, mCost := 64, tCost := 1, pCost := 8, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := false, j1 := 0, j2 := 7,
      memBlocksProvided := 63, expectedHex := "", expectedBlockCount := 64, expectedAccept := false }
  , { id := "RW-30", cat := .refWindow, subMode := 0, description := "Reject 95 blocks provided for p=8, m'=96",
      alg := 0, ver := 19, mCost := 96, tCost := 1, pCost := 8, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := false, j1 := 0, j2 := 5,
      memBlocksProvided := 95, expectedHex := "", expectedBlockCount := 96, expectedAccept := false }
  , { id := "RW-31", cat := .refWindow, subMode := 0, description := "Reject 0 blocks provided for V0x10 p=4, m'=32",
      alg := 2, ver := 16, mCost := 32, tCost := 1, pCost := 4, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 1, blockIdx := 0, sameLane := false, j1 := 0, j2 := 1,
      memBlocksProvided := 0, expectedHex := "", expectedBlockCount := 32, expectedAccept := false }
  , { id := "RW-32", cat := .refWindow, subMode := 0, description := "Reject 60 blocks provided for p=1, m'=64",
      alg := 2, ver := 19, mCost := 64, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 1, sliceIdx := 0, blockIdx := 0, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 60, expectedHex := "", expectedBlockCount := 64, expectedAccept := false }
  ]

/-- Category 5: `rfc9106_kat` (32 vectors: 16 accept, 16 reject). -/
def rfc9106KatVectors : List Argon2Vector :=
  [ -- 16 Accept: Official RFC 9106 §5 + PHC Reference KATs
    { id := "KT-01", cat := .rfc9106Kat, subMode := 0, description := "RFC 9106 §5.1 Argon2d V0x13 KAT (m=32, t=3, p=4)",
      alg := 0, ver := 19, mCost := 32, tCost := 3, pCost := 4, tagLen := 32,
      pwd := "RFC9106_KAT", pwdLen := 11, salt := "RFC9106_SALT", saltLen := 12, secret := "RFC9106_SEC", secretLen := 11, ad := "RFC9106_AD", adLen := 10,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "512b391b6f1162975371d30919734294f868e3be3984f3c1a13a4db9fabe4acb",
      expectedBlockCount := 32, expectedAccept := true }
  , { id := "KT-02", cat := .rfc9106Kat, subMode := 0, description := "RFC 9106 §5.2 Argon2i V0x13 KAT (m=32, t=3, p=4)",
      alg := 1, ver := 19, mCost := 32, tCost := 3, pCost := 4, tagLen := 32,
      pwd := "RFC9106_KAT", pwdLen := 11, salt := "RFC9106_SALT", saltLen := 12, secret := "RFC9106_SEC", secretLen := 11, ad := "RFC9106_AD", adLen := 10,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "c814d9d1dc7f37aa13f0d77f2494bda1c8de6b016dd388d29952a4c4672b6ce8",
      expectedBlockCount := 32, expectedAccept := true }
  , { id := "KT-03", cat := .rfc9106Kat, subMode := 0, description := "RFC 9106 §5.3 Argon2id V0x13 KAT (m=32, t=3, p=4)",
      alg := 2, ver := 19, mCost := 32, tCost := 3, pCost := 4, tagLen := 32,
      pwd := "RFC9106_KAT", pwdLen := 11, salt := "RFC9106_SALT", saltLen := 12, secret := "RFC9106_SEC", secretLen := 11, ad := "RFC9106_AD", adLen := 10,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "0d640df58d78766c08c037a34a8b53c9d01ef0452d75b65eb52520e96b01e659",
      expectedBlockCount := 32, expectedAccept := true }
  , { id := "KT-04", cat := .rfc9106Kat, subMode := 0, description := "Argon2d V0x10 KAT (m=32, t=3, p=4)",
      alg := 0, ver := 16, mCost := 32, tCost := 3, pCost := 4, tagLen := 32,
      pwd := "RFC9106_KAT", pwdLen := 11, salt := "RFC9106_SALT", saltLen := 12, secret := "RFC9106_SEC", secretLen := 11, ad := "RFC9106_AD", adLen := 10,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "96a9d4e5a1734092c85e29f410a45914a5dd1f5cbf08b2670da68a0285abf32b",
      expectedBlockCount := 32, expectedAccept := true }
  , { id := "KT-05", cat := .rfc9106Kat, subMode := 0, description := "Argon2i V0x10 KAT (m=32, t=3, p=4)",
      alg := 1, ver := 16, mCost := 32, tCost := 3, pCost := 4, tagLen := 32,
      pwd := "RFC9106_KAT", pwdLen := 11, salt := "RFC9106_SALT", saltLen := 12, secret := "RFC9106_SEC", secretLen := 11, ad := "RFC9106_AD", adLen := 10,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "87aeedd6517ab830cd9765cd8231abb2e647a5dee08f7c05e02fcb763335d0fd",
      expectedBlockCount := 32, expectedAccept := true }
  , { id := "KT-06", cat := .rfc9106Kat, subMode := 0, description := "Argon2id V0x10 KAT (m=32, t=3, p=4)",
      alg := 2, ver := 16, mCost := 32, tCost := 3, pCost := 4, tagLen := 32,
      pwd := "RFC9106_KAT", pwdLen := 11, salt := "RFC9106_SALT", saltLen := 12, secret := "RFC9106_SEC", secretLen := 11, ad := "RFC9106_AD", adLen := 10,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "b64615f07789b66b645b67ee9ed3b377ae350b6bfcbb0fc95141ea8f322613c0",
      expectedBlockCount := 32, expectedAccept := true }
  , { id := "KT-07", cat := .rfc9106Kat, subMode := 0, description := "PHC Argon2i V0x13 KAT (m=256, t=2, p=1)",
      alg := 1, ver := 19, mCost := 256, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 256, expectedHex := "89e9029f4637b295beb027056a7336c414fadd43f6b208645281cb214a56452f",
      expectedBlockCount := 256, expectedAccept := true }
  , { id := "KT-08", cat := .rfc9106Kat, subMode := 0, description := "PHC Argon2i V0x13 KAT (m=256, t=2, p=2)",
      alg := 1, ver := 19, mCost := 256, tCost := 2, pCost := 2, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 256, expectedHex := "4ff5ce2769a1d7f4c8a491df09d41a9fbe90e5eb02155a13e4c01e20cd4eab61",
      expectedBlockCount := 256, expectedAccept := true }
  , { id := "KT-09", cat := .rfc9106Kat, subMode := 0, description := "PHC Argon2id V0x13 KAT (m=256, t=2, p=1)",
      alg := 2, ver := 19, mCost := 256, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 256, expectedHex := "9dfeb910e80bad0311fee20f9c0e2b12c17987b4cac90c2ef54d5b3021c68bfe",
      expectedBlockCount := 256, expectedAccept := true }
  , { id := "KT-10", cat := .rfc9106Kat, subMode := 0, description := "PHC Argon2id V0x13 KAT (m=256, t=2, p=2)",
      alg := 2, ver := 19, mCost := 256, tCost := 2, pCost := 2, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 256, expectedHex := "6d093c501fd5999645e0ea3bf620d7b8be7fd2db59c20d9fff9539da2bf57037",
      expectedBlockCount := 256, expectedAccept := true }
  , { id := "KT-11", cat := .rfc9106Kat, subMode := 0, description := "PHC Argon2i V0x10 KAT (m=256, t=2, p=1)",
      alg := 1, ver := 16, mCost := 256, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 256, expectedHex := "fd4dd83d762c49bdeaf57c47bdcd0c2f1babf863fdeb490df63ede9975fccf06",
      expectedBlockCount := 256, expectedAccept := true }
  , { id := "KT-12", cat := .rfc9106Kat, subMode := 0, description := "PHC Argon2i V0x10 KAT (m=256, t=2, p=2)",
      alg := 1, ver := 16, mCost := 256, tCost := 2, pCost := 2, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "", secretLen := 0, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 256, expectedHex := "b6c11560a6a9d61eac706b79a2f97d68b4463aa3ad87e00c07e2b01e90c564fb",
      expectedBlockCount := 256, expectedAccept := true }
  , { id := "KT-13", cat := .rfc9106Kat, subMode := 5, description := "PHC string verify: Argon2id V0x13 m=256,t=2,p=1",
      alg := 2, ver := 19, mCost := 256, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "PHC_VERIFY", secretLen := 10, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 256, expectedHex := "$argon2id$v=19$m=256,t=2,p=1$c29tZXNhbHQ$nf65EOgLrQMR/uIPnA4rEsF5h7TKyQwu9U1bMCHGi/4",
      expectedBlockCount := 256, expectedAccept := true }
  , { id := "KT-14", cat := .rfc9106Kat, subMode := 5, description := "PHC string verify: Argon2id V0x13 m=256,t=2,p=2",
      alg := 2, ver := 19, mCost := 256, tCost := 2, pCost := 2, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "PHC_VERIFY", secretLen := 10, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 256, expectedHex := "$argon2id$v=19$m=256,t=2,p=2$c29tZXNhbHQ$bQk8UB/VmZZF4Oo79iDXuL5/0ttZwg2f/5U52iv1cDc",
      expectedBlockCount := 256, expectedAccept := true }
  , { id := "KT-15", cat := .rfc9106Kat, subMode := 5, description := "PHC string verify: Argon2d V0x10 with associated data",
      alg := 0, ver := 16, mCost := 32, tCost := 2, pCost := 3, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "PHC_VERIFY", secretLen := 10, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "$argon2d$v=16$m=32,t=2,p=3,data=Dw8PDw8P$AAAAAAAAAAA$KnH4gniiaFnDvlA1xev3yovC4cnrrI6tnHOYtmja90o",
      expectedBlockCount := 32, expectedAccept := true }
  , { id := "KT-16", cat := .rfc9106Kat, subMode := 5, description := "PHC string verify: Argon2d V0x10 with keyid and data",
      alg := 0, ver := 16, mCost := 32, tCost := 2, pCost := 3, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "PHC_VERIFY", secretLen := 10, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "$argon2d$v=16$m=32,t=2,p=3,keyid=8PDw8A,data=Dw8PDw8P$AAAAAAAAAAA$KnH4gniiaFnDvlA1xev3yovC4cnrrI6tnHOYtmja90o",
      expectedBlockCount := 32, expectedAccept := true }
  -- 16 Reject: Wrong password, tampered tag, invalid PHC encodings
  , { id := "KT-17", cat := .rfc9106Kat, subMode := 6, description := "Reject wrong password against Argon2id V0x13 PHC hash",
      alg := 2, ver := 19, mCost := 256, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "sassword", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "WRONG_PWD", secretLen := 9, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 256, expectedHex := "$argon2id$v=19$m=256,t=2,p=1$c29tZXNhbHQ$nf65EOgLrQMR/uIPnA4rEsF5h7TKyQwu9U1bMCHGi/4",
      expectedBlockCount := 256, expectedAccept := false }
  , { id := "KT-18", cat := .rfc9106Kat, subMode := 6, description := "Reject wrong password against Argon2id p=2 PHC hash",
      alg := 2, ver := 19, mCost := 256, tCost := 2, pCost := 2, tagLen := 32,
      pwd := "passwore", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "WRONG_PWD", secretLen := 9, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 256, expectedHex := "$argon2id$v=19$m=256,t=2,p=2$c29tZXNhbHQ$bQk8UB/VmZZF4Oo79iDXuL5/0ttZwg2f/5U52iv1cDc",
      expectedBlockCount := 256, expectedAccept := false }
  , { id := "KT-19", cat := .rfc9106Kat, subMode := 6, description := "Reject wrong password against Argon2i V0x13 PHC hash",
      alg := 1, ver := 19, mCost := 256, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "wrongpwd", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "WRONG_PWD", secretLen := 9, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 256, expectedHex := "$argon2i$v=19$m=256,t=2,p=1$c29tZXNhbHQ$iekCn0Y3spW+sCcFanM2xBT63UP2sghkUoHLIUpWRS8",
      expectedBlockCount := 256, expectedAccept := false }
  , { id := "KT-20", cat := .rfc9106Kat, subMode := 6, description := "Reject wrong password against Argon2d V0x10 AD PHC hash",
      alg := 0, ver := 16, mCost := 32, tCost := 2, pCost := 3, tagLen := 32,
      pwd := "sassword", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "WRONG_PWD", secretLen := 9, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "$argon2d$v=16$m=32,t=2,p=3,data=Dw8PDw8P$AAAAAAAAAAA$KnH4gniiaFnDvlA1xev3yovC4cnrrI6tnHOYtmja90o",
      expectedBlockCount := 32, expectedAccept := false }
  , { id := "KT-21", cat := .rfc9106Kat, subMode := 7, description := "Reject tampered tag bit on RFC 9106 §5.1 Argon2d KAT",
      alg := 0, ver := 19, mCost := 32, tCost := 3, pCost := 4, tagLen := 32,
      pwd := "RFC9106_KAT", pwdLen := 11, salt := "RFC9106_SALT", saltLen := 12, secret := "BAD_TAG", secretLen := 7, ad := "RFC9106_AD", adLen := 10,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "512b391b6f1162975371d30919734294f868e3be3984f3c1a13a4db9fabe4aca",
      expectedBlockCount := 32, expectedAccept := false }
  , { id := "KT-22", cat := .rfc9106Kat, subMode := 7, description := "Reject tampered tag bit on RFC 9106 §5.2 Argon2i KAT",
      alg := 1, ver := 19, mCost := 32, tCost := 3, pCost := 4, tagLen := 32,
      pwd := "RFC9106_KAT", pwdLen := 11, salt := "RFC9106_SALT", saltLen := 12, secret := "BAD_TAG", secretLen := 7, ad := "RFC9106_AD", adLen := 10,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "c814d9d1dc7f37aa13f0d77f2494bda1c8de6b016dd388d29952a4c4672b6ce9",
      expectedBlockCount := 32, expectedAccept := false }
  , { id := "KT-23", cat := .rfc9106Kat, subMode := 7, description := "Reject tampered tag bit on RFC 9106 §5.3 Argon2id KAT",
      alg := 2, ver := 19, mCost := 32, tCost := 3, pCost := 4, tagLen := 32,
      pwd := "RFC9106_KAT", pwdLen := 11, salt := "RFC9106_SALT", saltLen := 12, secret := "BAD_TAG", secretLen := 7, ad := "RFC9106_AD", adLen := 10,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "0d640df58d78766c08c037a34a8b53c9d01ef0452d75b65eb52520e96b01e658",
      expectedBlockCount := 32, expectedAccept := false }
  , { id := "KT-24", cat := .rfc9106Kat, subMode := 7, description := "Reject cross-variant tag: Argon2d tag checked under Argon2id",
      alg := 2, ver := 19, mCost := 32, tCost := 3, pCost := 4, tagLen := 32,
      pwd := "RFC9106_KAT", pwdLen := 11, salt := "RFC9106_SALT", saltLen := 12, secret := "BAD_TAG", secretLen := 7, ad := "RFC9106_AD", adLen := 10,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "512b391b6f1162975371d30919734294f868e3be3984f3c1a13a4db9fabe4acb",
      expectedBlockCount := 32, expectedAccept := false }
  , { id := "KT-25", cat := .rfc9106Kat, subMode := 7, description := "Reject cross-variant tag: Argon2i tag checked under Argon2id",
      alg := 2, ver := 19, mCost := 32, tCost := 3, pCost := 4, tagLen := 32,
      pwd := "RFC9106_KAT", pwdLen := 11, salt := "RFC9106_SALT", saltLen := 12, secret := "BAD_TAG", secretLen := 7, ad := "RFC9106_AD", adLen := 10,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "c814d9d1dc7f37aa13f0d77f2494bda1c8de6b016dd388d29952a4c4672b6ce8",
      expectedBlockCount := 32, expectedAccept := false }
  , { id := "KT-26", cat := .rfc9106Kat, subMode := 7, description := "Reject cross-version tag: V0x10 tag checked under V0x13",
      alg := 2, ver := 19, mCost := 32, tCost := 3, pCost := 4, tagLen := 32,
      pwd := "RFC9106_KAT", pwdLen := 11, salt := "RFC9106_SALT", saltLen := 12, secret := "BAD_TAG", secretLen := 7, ad := "RFC9106_AD", adLen := 10,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 32, expectedHex := "b64615f07789b66b645b67ee9ed3b377ae350b6bfcbb0fc95141ea8f322613c0",
      expectedBlockCount := 32, expectedAccept := false }
  , { id := "KT-27", cat := .rfc9106Kat, subMode := 8, description := "Reject PHC string with invalid version v=42",
      alg := 1, ver := 42, mCost := 256, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "BAD_PHC", secretLen := 7, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 256, expectedHex := "$argon2i$v=42$m=256,t=2,p=1$c29tZXNhbHQ$iekCn0Y3spW+sCcFanM2xBT63UP2sghkUoHLIUpWRS8",
      expectedBlockCount := 256, expectedAccept := false }
  , { id := "KT-28", cat := .rfc9106Kat, subMode := 8, description := "Reject PHC string with m=0",
      alg := 1, ver := 19, mCost := 0, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "BAD_PHC", secretLen := 7, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "$argon2i$v=19$m=0,t=2,p=1$c29tZXNhbHQ$iekCn0Y3spW+sCcFanM2xBT63UP2sghkUoHLIUpWRS8",
      expectedBlockCount := 0, expectedAccept := false }
  , { id := "KT-29", cat := .rfc9106Kat, subMode := 8, description := "Reject PHC string with t=0",
      alg := 1, ver := 19, mCost := 256, tCost := 0, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "BAD_PHC", secretLen := 7, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 256, expectedHex := "$argon2i$v=19$m=256,t=0,p=1$c29tZXNhbHQ$iekCn0Y3spW+sCcFanM2xBT63UP2sghkUoHLIUpWRS8",
      expectedBlockCount := 256, expectedAccept := false }
  , { id := "KT-30", cat := .rfc9106Kat, subMode := 8, description := "Reject PHC string with p=0",
      alg := 1, ver := 19, mCost := 256, tCost := 2, pCost := 0, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "BAD_PHC", secretLen := 7, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 256, expectedHex := "$argon2i$v=19$m=256,t=2,p=0$c29tZXNhbHQ$iekCn0Y3spW+sCcFanM2xBT63UP2sghkUoHLIUpWRS8",
      expectedBlockCount := 256, expectedAccept := false }
  , { id := "KT-31", cat := .rfc9106Kat, subMode := 8, description := "Reject PHC string with non-numeric m=dummy",
      alg := 1, ver := 19, mCost := 0, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "BAD_PHC", secretLen := 7, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 0, expectedHex := "$argon2i$v=19$m=dummy,t=2,p=1$c29tZXNhbHQ$iekCn0Y3spW+sCcFanM2xBT63UP2sghkUoHLIUpWRS8",
      expectedBlockCount := 0, expectedAccept := false }
  , { id := "KT-32", cat := .rfc9106Kat, subMode := 8, description := "Reject PHC string with malformed B64 data=dummy",
      alg := 1, ver := 19, mCost := 256, tCost := 2, pCost := 1, tagLen := 32,
      pwd := "password", pwdLen := 8, salt := "somesalt", saltLen := 8, secret := "BAD_PHC", secretLen := 7, ad := "", adLen := 0,
      passIdx := 0, sliceIdx := 0, blockIdx := 2, sameLane := true, j1 := 0, j2 := 0,
      memBlocksProvided := 256, expectedHex := "$argon2i$v=19$m=256,t=2,p=1,data=dummy$c29tZXNhbHQ$iekCn0Y3spW+sCcFanM2xBT63UP2sghkUoHLIUpWRS8",
      expectedBlockCount := 256, expectedAccept := false }
  ]

/-- Full 160-vector balanced golden parity corpus (`80` accept + `80` reject). -/
def allGoldenVectors : List Argon2Vector :=
  paramsSegmentVectors ++ h0HPrimeVectors ++ addressingModeVectors ++
  refWindowVectors ++ rfc9106KatVectors

/-- Count vectors with `expectedAccept = true`. -/
def countAccept : List Argon2Vector → Nat
  | [] => 0
  | v :: vs => (if v.expectedAccept then 1 else 0) + countAccept vs

/-- Count vectors with `expectedAccept = false`. -/
def countReject : List Argon2Vector → Nat
  | [] => 0
  | v :: vs => (if v.expectedAccept then 0 else 1) + countReject vs

/-- Check that every vector's Lean Tier-2 verdict equals `expectedAccept`. -/
def allLeanAgree : List Argon2Vector → Bool
  | [] => true
  | v :: vs => (evalVector v == v.expectedAccept) && allLeanAgree vs

end Argon2CodeCert.Spec
