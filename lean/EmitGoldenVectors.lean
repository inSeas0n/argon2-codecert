/-
  EmitGoldenVectors — Deterministic Single-Trailing-LF JSON Emitter for 160 Balanced
  Argon2CodeCert Golden Vectors (`--stdout` or optional output path).
  Uses `ConstellationCore.WireJson.jsonStr`; zero Mathlib.
-/

import Vendor.ConstellationCoreSingle
import Argon2CodeCert.Spec.VectorSchema

open ConstellationCore.WireJson
open Argon2CodeCert.Spec

private def argon2JoinWith (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ argon2JoinWith sep xs

private def argon2BoolLit (b : Bool) : String :=
  match b with
  | true => "true"
  | false => "false"

private def renderOneVector (v : Argon2Vector) : String :=
  let leanOut := evalVector v
  "    {" ++
    "\"id\": " ++ jStr v.id ++ ", " ++
    "\"category\": " ++ jStr (vectorCatLabel v.cat) ++ ", " ++
    "\"description\": " ++ jStr v.description ++ ", " ++
    "\"alg\": " ++ toString v.alg ++ ", " ++
    "\"ver\": " ++ toString v.ver ++ ", " ++
    "\"m_cost\": " ++ toString v.mCost ++ ", " ++
    "\"t_cost\": " ++ toString v.tCost ++ ", " ++
    "\"p_cost\": " ++ toString v.pCost ++ ", " ++
    "\"tag_len\": " ++ toString v.tagLen ++ ", " ++
    "\"pwd\": " ++ jStr v.pwd ++ ", " ++
    "\"salt\": " ++ jStr v.salt ++ ", " ++
    "\"secret\": " ++ jStr v.secret ++ ", " ++
    "\"ad\": " ++ jStr v.ad ++ ", " ++
    "\"pass_idx\": " ++ toString v.passIdx ++ ", " ++
    "\"slice_idx\": " ++ toString v.sliceIdx ++ ", " ++
    "\"block_idx\": " ++ toString v.blockIdx ++ ", " ++
    "\"same_lane\": " ++ argon2BoolLit v.sameLane ++ ", " ++
    "\"j1\": " ++ toString v.j1 ++ ", " ++
    "\"j2\": " ++ toString v.j2 ++ ", " ++
    "\"mem_blocks_provided\": " ++ toString v.memBlocksProvided ++ ", " ++
    "\"expected_hex\": " ++ jStr v.expectedHex ++ ", " ++
    "\"expected_block_count\": " ++ toString v.expectedBlockCount ++ ", " ++
    "\"expected_accept\": " ++ argon2BoolLit v.expectedAccept ++ ", " ++
    "\"lean_accept\": " ++ argon2BoolLit leanOut ++
  "}"

private def argon2BuildGoldenJson : String :=
  let vecs := allGoldenVectors
  let rows := vecs.map renderOneVector
  let acc := countAccept vecs
  let rej := countReject vecs
  "{\n" ++
  "  \"schema_version\": \"argon2-codecert-golden-v1\",\n" ++
  "  \"upstream_target\": \"RustCrypto/password-hashes@b26f94fc39afe15839caef7d5dd1a505f2d10a4a\",\n" ++
  "  \"total_vectors\": " ++ toString vecs.length ++ ",\n" ++
  "  \"accept_vectors\": " ++ toString acc ++ ",\n" ++
  "  \"reject_vectors\": " ++ toString rej ++ ",\n" ++
  "  \"vectors\": [\n" ++
  argon2JoinWith ",\n" rows ++ "\n" ++
  "  ]\n" ++
  "}\n"

def main (args : List String) : IO Unit := do
  let out := argon2BuildGoldenJson
  match args with
  | ["--stdout"] => IO.print out
  | [] => IO.print out
  | [outPath] => IO.FS.writeFile outPath out
  | _ => IO.print out
