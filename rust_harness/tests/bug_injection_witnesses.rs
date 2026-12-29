#![forbid(unsafe_code)]

//! Live BugInjection mutant witness tests (`M01..M04`) driving read-only
//! `third_party/password-hashes/argon2`. On clean upstream all 4 tests pass;
//! under each isolated TempDir mutant diff, the corresponding test fails strictly
//! at runtime with its canonical `WITNESS_M0*` token.

use argon2::{Algorithm, Argon2, Error, Params, Version};
use argon2_codecert_harness::{RFC9106_ARGON2ID_V13_HEX, hex_encode, rfc9106_kat_params};
use std::panic::{AssertUnwindSafe, catch_unwind};

#[test]
fn witness_m01_params_floor_bypass() {
    // Hunk 1: m_cost < 8 * p_cost (m = 8, p = 2 => 8 < 16) MUST be rejected
    let r_mem = Params::new(8, 1, 2, Some(32));
    if r_mem != Err(Error::MemoryTooLittle) {
        panic!(
            "WITNESS_M01_PARAMS_FLOOR_BYPASSED: m=8, p=2 (< 8*p=16) returned {:?} instead of Err(MemoryTooLittle)",
            r_mem
        );
    }

    // Hunk 2: t_cost < 1 (t = 0) MUST be rejected
    let r_time = Params::new(8, 0, 1, Some(32));
    if r_time != Err(Error::TimeTooSmall) {
        panic!(
            "WITNESS_M01_PARAMS_FLOOR_BYPASSED: t=0 (< 1) returned {:?} instead of Err(TimeTooSmall)",
            r_time
        );
    }
}

#[test]
fn witness_m02_argon2id_pass0_data_independent() {
    let params = rfc9106_kat_params();
    let ctx = Argon2::new_with_secret(&[0x03u8; 8], Algorithm::Argon2id, Version::V0x13, params)
        .expect("RFC 9106 Argon2id context must construct");
    let mut out = [0u8; 32];
    ctx.hash_password_into(&[0x01u8; 32], &[0x02u8; 16], &mut out)
        .expect("RFC 9106 Argon2id KAT must succeed");
    let got = hex_encode(&out);
    if got != RFC9106_ARGON2ID_V13_HEX {
        panic!(
            "WITNESS_M02_ARGON2ID_PASS0_SIDECHANNEL_EXPOSED: Argon2id V0x13 tag mismatch got={got} expected={RFC9106_ARGON2ID_V13_HEX}"
        );
    }
}

#[test]
fn witness_m03_h0_len_prefix_collision() {
    let params = Params::new(8, 1, 1, Some(32)).expect("m=8, t=1, p=1 valid");
    let ctx = Argon2::new(Algorithm::Argon2id, Version::V0x13, params);

    // Distinct (password, salt) pairs with identical concatenation "abcdefghijkl" and len(salt) >= 8
    let mut tag1 = [0u8; 32];
    let mut tag2 = [0u8; 32];
    ctx.hash_password_into(b"ab", b"cdefghijkl", &mut tag1)
        .expect("first hash succeeds");
    ctx.hash_password_into(b"abc", b"defghijkl", &mut tag2)
        .expect("second hash succeeds");

    if tag1 == tag2 {
        panic!(
            "WITNESS_M03_H0_DOMAIN_COLLISION: H_0 collision between (\"ab\",\"cdefghijkl\") and (\"abc\",\"defghijkl\"): tag={}",
            hex_encode(&tag1)
        );
    }

    // Also verify RFC 9106 §5.3 KAT so dropping either length prefix alone is caught
    let kat_ctx = Argon2::new_with_secret(
        &[0x03u8; 8],
        Algorithm::Argon2id,
        Version::V0x13,
        rfc9106_kat_params(),
    )
    .expect("KAT ctx");
    let mut kat_out = [0u8; 32];
    kat_ctx
        .hash_password_into(&[0x01u8; 32], &[0x02u8; 16], &mut kat_out)
        .expect("KAT hash");
    if hex_encode(&kat_out) != RFC9106_ARGON2ID_V13_HEX {
        panic!(
            "WITNESS_M03_H0_DOMAIN_COLLISION: RFC 9106 H_0 framing mismatch got={}",
            hex_encode(&kat_out)
        );
    }
}

#[test]
fn witness_m04_ref_block_window_mapping() {
    // Wrap live Argon2 execution in catch_unwind so both SegmentView OOB/slice-isolation
    // runtime panics AND wrong-window digest corruption emit the canonical WITNESS_M04 token.
    let res = catch_unwind(AssertUnwindSafe(|| {
        let kat_ctx = Argon2::new_with_secret(
            &[0x03u8; 8],
            Algorithm::Argon2id,
            Version::V0x13,
            rfc9106_kat_params(),
        )
        .expect("KAT ctx");
        let mut kat_out = [0u8; 32];
        kat_ctx
            .hash_password_into(&[0x01u8; 32], &[0x02u8; 16], &mut kat_out)
            .expect("KAT hash");
        hex_encode(&kat_out)
    }));

    match res {
        Err(_) => {
            panic!(
                "WITNESS_M04_REF_WINDOW_MAPPING_VIOLATED: live Argon2 panicked during reference-block indexing (OOB or concurrent-slice aliasing)"
            );
        }
        Ok(got) if got != RFC9106_ARGON2ID_V13_HEX => {
            panic!(
                "WITNESS_M04_REF_WINDOW_MAPPING_VIOLATED: reference-block window corruption produced wrong tag got={got} expected={RFC9106_ARGON2ID_V13_HEX}"
            );
        }
        Ok(_) => {}
    }
}
