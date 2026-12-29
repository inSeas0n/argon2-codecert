#![forbid(unsafe_code)]

//! Safe-Rust differential parity and bug-injection witness support for `Argon2CodeCert`.
//! Links directly to read-only `../third_party/password-hashes/argon2` with zero inline
//! Argon2 re-implementations.

use argon2::{Algorithm, AssociatedData, Params, ParamsBuilder, Version};

/// Official RFC 9106 §5.1 Argon2d V0x13 32-byte tag (`m=32, t=3, p=4`).
pub const RFC9106_ARGON2D_V13_HEX: &str =
    "512b391b6f1162975371d30919734294f868e3be3984f3c1a13a4db9fabe4acb";

/// Official RFC 9106 §5.2 Argon2i V0x13 32-byte tag (`m=32, t=3, p=4`).
pub const RFC9106_ARGON2I_V13_HEX: &str =
    "c814d9d1dc7f37aa13f0d77f2494bda1c8de6b016dd388d29952a4c4672b6ce8";

/// Official RFC 9106 §5.3 Argon2id V0x13 32-byte tag (`m=32, t=3, p=4`).
pub const RFC9106_ARGON2ID_V13_HEX: &str =
    "0d640df58d78766c08c037a34a8b53c9d01ef0452d75b65eb52520e96b01e659";

/// Lowercase hexadecimal encoding of a byte slice.
pub fn hex_encode(bytes: &[u8]) -> String {
    const LUT: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(LUT[(b >> 4) as usize] as char);
        out.push(LUT[(b & 0x0f) as usize] as char);
    }
    out
}

/// Convert numeric RFC 9106 algorithm code (`0`/`1`/`2`) to live `argon2::Algorithm`.
pub fn alg_from_code(code: u64) -> Option<Algorithm> {
    match code {
        0 => Some(Algorithm::Argon2d),
        1 => Some(Algorithm::Argon2i),
        2 => Some(Algorithm::Argon2id),
        _ => None,
    }
}

/// Convert numeric RFC 9106 version code (`16`/`19`) to live `argon2::Version`.
pub fn ver_from_code(code: u64) -> Option<Version> {
    u32::try_from(code).ok().and_then(|v| Version::try_from(v).ok())
}

/// Build the official RFC 9106 §5 KAT parameters (`m=32, t=3, p=4, ad=[0x04; 12]`).
pub fn rfc9106_kat_params() -> Params {
    let ad = AssociatedData::new(&[0x04u8; 12]).expect("12-byte AD is valid");
    ParamsBuilder::new()
        .m_cost(32)
        .t_cost(3)
        .p_cost(4)
        .data(ad)
        .build()
        .expect("RFC 9106 KAT params are valid")
}
