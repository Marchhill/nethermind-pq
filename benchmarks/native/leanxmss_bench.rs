//! Times the Rust reference implementation of leanXMSS (github.com/leanEthereum/leanVM, crates/lean_xmss) at the
//! commit that implements the draft of this library: two layers of trees of height 16, signatures of 2,404 bytes.
//! scripts/build-native-references.ps1 copies this file into the crate's examples, builds it with the reference's
//! own lock file and runs it; it prints "operation,microseconds" lines. The reference uses one thread.
//!
//! Arguments: the number of rounds for the slow operations (3), and optionally a folder to write test vectors
//! into: keys and signatures of the reference for the tests of this library.

use std::fmt::Write as _;
use std::time::Instant;

use lean_xmss::{LeanXmssExpandedSecretKey, LeanXmssPublicKey, key_gen, sign, verify};

/// Repeatable bytes (SplitMix64): the timing does not depend on them, and the vectors stay the same.
struct Stream(u64);

impl Stream {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn bytes(&mut self) -> [u8; 32] {
        let mut out = [0; 32];
        for chunk in out.chunks_exact_mut(8) {
            chunk.copy_from_slice(&self.next().to_le_bytes());
        }
        out
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut s, b| {
        let _ = write!(s, "{b:02x}");
        s
    })
}

fn vector(folder: &str, n: usize, seed: &[u8; 32], sk: &LeanXmssExpandedSecretKey, pk: &LeanXmssPublicKey, index: u32, message: &[u8; 32]) {
    let signature = sign(sk, message, index);
    assert!(verify(pk, message, &signature));
    let text = format!(
        "seed = {}\nindex = {:08x}\nmessage = {}\npublic_key = {}\nsignature = {}\n",
        hex(seed),
        index,
        hex(message),
        hex(&pk.to_bytes()),
        hex(&signature.to_bytes())
    );
    std::fs::write(format!("{folder}/LeanXmssRustVector{n}.txt"), text).expect("writing a vector");
}

fn main() {
    let rounds: usize = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(3);
    let vectors = std::env::args().nth(2);
    let mut stream = Stream(2026);
    let seed = stream.bytes();

    let mut best = f64::MAX;
    let mut keys = None;
    for _ in 0..rounds {
        let start = Instant::now();
        let pair = key_gen(&seed);
        best = best.min(start.elapsed().as_secs_f64());
        keys = Some(pair);
    }
    let (sk, pk) = keys.unwrap();
    println!("keygen (the top tree),{:.3}", best * 1e6);

    // A bottom tree and the top layer's signature of its root. The key keeps the last eight.
    let mut best = f64::MAX;
    for tree in (0..rounds.min(7) as u32).rev() {
        let start = Instant::now();
        sk.prepare(tree << 16);
        best = best.min(start.elapsed().as_secs_f64());
    }
    println!("a new bottom tree and its top-layer signature,{:.3}", best * 1e6);

    const COUNT: usize = 512;
    let messages: Vec<[u8; 32]> = (0..COUNT).map(|_| stream.bytes()).collect();
    let start = Instant::now();
    let signatures: Vec<_> = (0..COUNT).map(|i| sign(&sk, &messages[i], i as u32)).collect();
    println!("sign (average over {} messages),{:.3}", COUNT, start.elapsed().as_secs_f64() * 1e6 / COUNT as f64);

    let mut best = f64::MAX;
    for _ in 0..21 {
        let start = Instant::now();
        let mut valid = true;
        for i in 0..COUNT {
            valid &= verify(&pk, &messages[i], &signatures[i]);
        }
        assert!(valid, "a signature of the reference did not verify");
        best = best.min(start.elapsed().as_secs_f64() / COUNT as f64);
    }
    println!("verify (average over {} signatures),{:.3}", COUNT, best * 1e6);

    if let Some(folder) = vectors {
        vector(&folder, 1, &seed, &sk, &pk, 0, &messages[0]);
        vector(&folder, 2, &seed, &sk, &pk, (3 << 16) + 40_000, &messages[1]);
        let other = stream.bytes();
        let (sk, pk) = key_gen(&other);
        vector(&folder, 3, &other, &sk, &pk, u32::MAX, &messages[2]);
    }
}
