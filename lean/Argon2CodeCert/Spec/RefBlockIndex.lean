/-
  Argon2CodeCert.Spec.RefBlockIndex — Tier-2 Executable Model of RFC 9106 §3.4 Reference Indexing
  Mirrors `fill_blocks` (`argon2/src/lib.rs`) and `SegmentView::get_block` (`argon2/src/memory.rs`).
-/

import Argon2CodeCert.Spec.SecuritySpec

namespace Argon2CodeCert.Spec

open ConstellationCore.CryptoPrim

/-- Reference lane selection (`argon2/src/lib.rs` lines 478-482):
    Pass 0 Slice 0 must stay in `lane`; otherwise `J_2 mod p`. -/
def refLaneOf (pass slice lane p j2 : Nat) : Nat :=
  if pass = 0 ∧ slice = 0 then lane else j2 % p

/-- Reference area size `|W|` (`argon2/src/lib.rs` lines 484-500). -/
def referenceAreaSize (pass slice segLen block : Nat) (sameLane : Bool) : Nat :=
  if pass = 0 then
    if slice = 0 then
      block - 1
    else if sameLane then
      slice * segLen + block - 1
    else
      slice * segLen - (if block = 0 then 1 else 0)
  else
    if sameLane then
      3 * segLen + block - 1
    else
      3 * segLen - (if block = 0 then 1 else 0)

/-- RFC 9106 §3.4.2 quadratic mapping `z = |W| - 1 - floor(|W| * floor(J_1^2 / 2^32) / 2^32)`
    mirroring `argon2/src/lib.rs` lines 504-508. -/
def mapQuadratic (w j1 : Nat) : Nat :=
  let x := (j1 * j1) / POW32
  let y := (w * x) / POW32
  w - 1 - y

/-- Ring start position (`argon2/src/lib.rs` lines 511-515). -/
def startPosition (pass slice segLen : Nat) : Nat :=
  if pass ≠ 0 ∧ slice ≠ ARGON2_SYNC_POINTS - 1 then
    (slice + 1) * segLen
  else
    0

/-- Reference block index within `ref_lane` (`0 <= idx < 4 * segLen`). -/
def refLaneIndex (pass slice segLen block : Nat) (sameLane : Bool) (j1 : Nat) : Nat :=
  let w := referenceAreaSize pass slice segLen block sameLane
  let z := mapQuadratic w j1
  let startPos := startPosition pass slice segLen
  (startPos + z) % (ARGON2_SYNC_POINTS * segLen)

/-- Global memory-array index of the referenced block (`0 <= idx < p * 4 * segLen`). -/
def refGlobalIndex (p pass slice lane segLen block j1 j2 : Nat) : Nat :=
  let rl := refLaneOf pass slice lane p j2
  let sameLane := decide (rl = lane)
  rl * (ARGON2_SYNC_POINTS * segLen) + refLaneIndex pass slice segLen block sameLane j1

/-- Current target block's global index. -/
def curGlobalIndex (lane slice segLen block : Nat) : Nat :=
  lane * (ARGON2_SYNC_POINTS * segLen) + slice * segLen + block

/-- `SegmentView::get_block` runtime safety assertion (`argon2/src/memory.rs` lines 135-136):
    in-bounds AND (same lane OR different slice). -/
def segmentIsolationOk (p curLane curSlice segLen refGlobal : Nat) : Bool :=
  let laneLen := ARGON2_SYNC_POINTS * segLen
  let blockCount := p * laneLen
  let refLane := refGlobal / laneLen
  let refSlice := (refGlobal / segLen) % ARGON2_SYNC_POINTS
  decide (refGlobal < blockCount ∧ (refLane = curLane ∨ refSlice ≠ curSlice))

end Argon2CodeCert.Spec
