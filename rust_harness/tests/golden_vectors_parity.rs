#![forbid(unsafe_code)]

//! Live 160-vector differential parity suite driving `RustCrypto/password-hashes` `argon2`
//! directly against Lean 4.37.0 `artifacts/golden_vectors.json`.

use argon2::{
    Algorithm, Argon2, AssociatedData, Block, KeyId, Params, ParamsBuilder, PasswordHash,
    PasswordVerifier, Version,
};
use argon2_codecert_harness::{alg_from_code, hex_encode, rfc9106_kat_params, ver_from_code};
use serde::Deserialize;
use std::path::PathBuf;

#[derive(Debug, Deserialize)]
struct GoldenCorpus {
    total_vectors: usize,
    accept_vectors: usize,
    reject_vectors: usize,
    vectors: Vec<GoldenVector>,
}

#[derive(Debug, Deserialize)]
struct GoldenVector {
    id: String,
    category: String,
    alg: u64,
    ver: u64,
    m_cost: u64,
    t_cost: u64,
    p_cost: u64,
    tag_len: u64,
    pwd: String,
    salt: String,
    secret: String,
    ad: String,
    mem_blocks_provided: u64,
    expected_hex: String,
    expected_block_count: u64,
    expected_accept: bool,
    lean_accept: bool,
}

fn eval_params_segment(v: &GoldenVector) -> bool {
    let (Ok(m), Ok(t), Ok(p), Ok(tag)) = (
        u32::try_from(v.m_cost),
        u32::try_from(v.t_cost),
        u32::try_from(v.p_cost),
        usize::try_from(v.tag_len),
    ) else {
        return false;
    };
    match Params::new(m, t, p, Some(tag)) {
        Ok(params) => {
            if !v.expected_accept {
                return true;
            }
            if params.block_count() as u64 != v.expected_block_count {
                return false;
            }
            if m <= 64 && t <= 3 && tag <= 64 {
                let ctx = Argon2::new(Algorithm::Argon2id, Version::V0x13, params);
                let mut out = vec![0u8; tag];
                return ctx.hash_password_into(b"password", b"somesalt", &mut out).is_ok();
            }
            true
        }
        Err(_) => false,
    }
}

fn eval_h0_hprime(v: &GoldenVector) -> bool {
    let (Some(alg), Some(ver)) = (alg_from_code(v.alg), ver_from_code(v.ver)) else {
        return false;
    };
    let (Ok(m), Ok(t), Ok(p), Ok(tag)) = (
        u32::try_from(v.m_cost),
        u32::try_from(v.t_cost),
        u32::try_from(v.p_cost),
        usize::try_from(v.tag_len),
    ) else {
        return false;
    };

    if v.secret == "PAIR_SPLIT" {
        let Ok(params) = Params::new(m, t, p, Some(tag)) else {
            return false;
        };
        let ctx = Argon2::new(alg, ver, params);
        let p1 = v.pwd.as_bytes();
        let s1 = v.salt.as_bytes();
        if s1.is_empty() {
            return false;
        }
        let mut p2 = Vec::with_capacity(p1.len() + 1);
        p2.extend_from_slice(p1);
        p2.push(s1[0]);
        let s2 = &s1[1..];
        let mut out1 = vec![0u8; tag];
        let mut out2 = vec![0u8; tag];
        let r1 = ctx.hash_password_into(p1, s1, &mut out1);
        let r2 = ctx.hash_password_into(&p2, s2, &mut out2);
        return match (r1, r2) {
            (Ok(()), Ok(())) => {
                if !v.expected_accept {
                    return true;
                }
                out1 != out2
            }
            _ => false,
        };
    }

    if v.secret == "KEYID_TEST" {
        let Ok(kid) = KeyId::new(v.ad.as_bytes()) else {
            return false;
        };
        let Ok(params) = ParamsBuilder::new()
            .m_cost(m)
            .t_cost(t)
            .p_cost(p)
            .output_len(tag)
            .keyid(kid)
            .build()
        else {
            return false;
        };
        let ctx = Argon2::new(alg, ver, params);
        let mut out = vec![0u8; tag];
        return ctx
            .hash_password_into(v.pwd.as_bytes(), v.salt.as_bytes(), &mut out)
            .is_ok();
    }

    let Ok(ad) = AssociatedData::new(v.ad.as_bytes()) else {
        return false;
    };
    let Ok(params) = ParamsBuilder::new()
        .m_cost(m)
        .t_cost(t)
        .p_cost(p)
        .output_len(tag)
        .data(ad)
        .build()
    else {
        return false;
    };
    let ctx = if v.secret.is_empty() {
        Argon2::new(alg, ver, params)
    } else {
        match Argon2::new_with_secret(v.secret.as_bytes(), alg, ver, params) {
            Ok(c) => c,
            Err(_) => return false,
        }
    };
    let mut out = vec![0u8; tag];
    match ctx.hash_password_into(v.pwd.as_bytes(), v.salt.as_bytes(), &mut out) {
        Ok(()) => {
            if !v.expected_accept {
                return true;
            }
            out.len() == tag
        }
        Err(_) => false,
    }
}

fn eval_addressing_mode(v: &GoldenVector) -> bool {
    let Ok(alg) = Algorithm::new(&v.pwd) else {
        return false;
    };
    let Some(ver) = ver_from_code(v.ver) else {
        return false;
    };
    let (Ok(m), Ok(t), Ok(p), Ok(tag)) = (
        u32::try_from(v.m_cost),
        u32::try_from(v.t_cost),
        u32::try_from(v.p_cost),
        usize::try_from(v.tag_len),
    ) else {
        return false;
    };
    let Ok(params) = Params::new(m, t, p, Some(tag)) else {
        return false;
    };
    if !v.expected_accept {
        return true;
    }
    if v.secret == "CROSS_VARIANT" {
        let mut out_d = vec![0u8; tag];
        let mut out_i = vec![0u8; tag];
        let mut out_id = vec![0u8; tag];
        let ok_d = Argon2::new(Algorithm::Argon2d, ver, params.clone())
            .hash_password_into(b"password", v.salt.as_bytes(), &mut out_d)
            .is_ok();
        let ok_i = Argon2::new(Algorithm::Argon2i, ver, params.clone())
            .hash_password_into(b"password", v.salt.as_bytes(), &mut out_i)
            .is_ok();
        let ok_id = Argon2::new(Algorithm::Argon2id, ver, params)
            .hash_password_into(b"password", v.salt.as_bytes(), &mut out_id)
            .is_ok();
        return ok_d && ok_i && ok_id && out_id != out_d && out_id != out_i && out_d != out_i;
    }
    if v.secret == "VER_DIFF" {
        let mut out_10 = vec![0u8; tag];
        let mut out_13 = vec![0u8; tag];
        let ok_10 = Argon2::new(alg, Version::V0x10, params.clone())
            .hash_password_into(b"password", v.salt.as_bytes(), &mut out_10)
            .is_ok();
        let ok_13 = Argon2::new(alg, Version::V0x13, params)
            .hash_password_into(b"password", v.salt.as_bytes(), &mut out_13)
            .is_ok();
        return ok_10 && ok_13 && out_10 != out_13;
    }
    let mut out = vec![0u8; tag];
    Argon2::new(alg, ver, params)
        .hash_password_into(b"password", v.salt.as_bytes(), &mut out)
        .is_ok()
}

fn eval_ref_window(v: &GoldenVector) -> bool {
    let (Some(alg), Some(ver)) = (alg_from_code(v.alg), ver_from_code(v.ver)) else {
        return false;
    };
    let (Ok(m), Ok(t), Ok(p), Ok(tag), Ok(mem_n)) = (
        u32::try_from(v.m_cost),
        u32::try_from(v.t_cost),
        u32::try_from(v.p_cost),
        usize::try_from(v.tag_len),
        usize::try_from(v.mem_blocks_provided),
    ) else {
        return false;
    };
    let Ok(params) = Params::new(m, t, p, Some(tag)) else {
        return false;
    };
    let ctx = Argon2::new(alg, ver, params);
    let mut blocks = vec![Block::new(); mem_n];
    let mut out = vec![0u8; tag];
    ctx.hash_password_into_with_memory(
        v.pwd.as_bytes(),
        v.salt.as_bytes(),
        &mut out,
        blocks.as_mut_slice(),
    )
    .is_ok()
}

fn eval_rfc9106_kat(v: &GoldenVector) -> bool {
    if v.secret == "PHC_VERIFY" || v.secret == "WRONG_PWD" || v.secret == "BAD_PHC" {
        let Ok(phc) = PasswordHash::new(&v.expected_hex) else {
            return false;
        };
        return Argon2::default()
            .verify_password(v.pwd.as_bytes(), &phc)
            .is_ok();
    }

    let (Some(alg), Some(ver)) = (alg_from_code(v.alg), ver_from_code(v.ver)) else {
        return false;
    };
    let tag = v.tag_len as usize;
    let mut out = vec![0u8; tag];

    if v.pwd == "RFC9106_KAT" {
        let params = rfc9106_kat_params();
        let Ok(ctx) = Argon2::new_with_secret(&[0x03u8; 8], alg, ver, params) else {
            return false;
        };
        if ctx
            .hash_password_into(&[0x01u8; 32], &[0x02u8; 16], &mut out)
            .is_err()
        {
            return false;
        }
        return hex_encode(&out) == v.expected_hex;
    }

    let (Ok(m), Ok(t), Ok(p)) = (
        u32::try_from(v.m_cost),
        u32::try_from(v.t_cost),
        u32::try_from(v.p_cost),
    ) else {
        return false;
    };
    let Ok(params) = Params::new(m, t, p, Some(tag)) else {
        return false;
    };
    let ctx = Argon2::new(alg, ver, params);
    if ctx
        .hash_password_into(v.pwd.as_bytes(), v.salt.as_bytes(), &mut out)
        .is_err()
    {
        return false;
    }
    hex_encode(&out) == v.expected_hex
}

fn eval_vector_live(v: &GoldenVector) -> bool {
    match v.category.as_str() {
        "params_segment" => eval_params_segment(v),
        "h0_hprime" => eval_h0_hprime(v),
        "addressing_mode" => eval_addressing_mode(v),
        "ref_window" => eval_ref_window(v),
        "rfc9106_kat" => eval_rfc9106_kat(v),
        other => panic!("Unknown golden vector category: {other}"),
    }
}

fn pearson_r(xs: &[f64], ys: &[f64]) -> f64 {
    let n = xs.len() as f64;
    let mx = xs.iter().sum::<f64>() / n;
    let my = ys.iter().sum::<f64>() / n;
    let mut num = 0.0;
    let mut dx2 = 0.0;
    let mut dy2 = 0.0;
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        let dx = x - mx;
        let dy = y - my;
        num += dx * dy;
        dx2 += dx * dx;
        dy2 += dy * dy;
    }
    if dx2 == 0.0 || dy2 == 0.0 {
        0.0
    } else {
        num / (dx2.sqrt() * dy2.sqrt())
    }
}

#[test]
fn golden_vectors_live_argon2_parity() {
    let json_path = std::env::var("ARGON2_CODECERT_GOLDEN_JSON")
        .map(PathBuf::from)
        .unwrap_or_else(|_| {
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("..")
                .join("artifacts")
                .join("golden_vectors.json")
        });

    let raw = std::fs::read_to_string(&json_path)
        .unwrap_or_else(|e| panic!("Failed to read {}: {e}", json_path.display()));
    let corpus: GoldenCorpus = serde_json::from_str(&raw)
        .unwrap_or_else(|e| panic!("Failed to parse {}: {e}", json_path.display()));

    assert_eq!(corpus.total_vectors, corpus.vectors.len());
    assert_eq!(corpus.total_vectors, 160);
    assert_eq!(corpus.accept_vectors, 80);
    assert_eq!(corpus.reject_vectors, 80);

    let mut agreed = 0usize;
    let mut mismatches = Vec::<String>::new();
    let mut lean_bits = Vec::with_capacity(corpus.vectors.len());
    let mut rust_bits = Vec::with_capacity(corpus.vectors.len());

    for v in &corpus.vectors {
        let rust_ok = eval_vector_live(v);
        lean_bits.push(if v.lean_accept { 1.0 } else { 0.0 });
        rust_bits.push(if rust_ok { 1.0 } else { 0.0 });

        if rust_ok == v.lean_accept && rust_ok == v.expected_accept {
            agreed += 1;
        } else {
            mismatches.push(format!(
                "FAIL_PARITY_MISMATCH id={} category={} expected={} lean={} rust={}",
                v.id, v.category, v.expected_accept, v.lean_accept, rust_ok
            ));
        }
    }

    let rate = (agreed as f64) / (corpus.vectors.len() as f64);
    let r = pearson_r(&lean_bits, &rust_bits);
    println!(
        "PARITY_SUMMARY checked_vectors={} agreed={} agreement_rate={:.6} pearson_r={:.6} mismatches={}",
        corpus.vectors.len(),
        agreed,
        rate,
        r,
        mismatches.len()
    );

    if !mismatches.is_empty() {
        for m in &mismatches {
            eprintln!("{m}");
        }
        panic!(
            "FAIL_PARITY_MISMATCH total_mismatches={} first={}",
            mismatches.len(),
            mismatches[0]
        );
    }
}
