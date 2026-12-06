//! Times the Rust reference implementation of leanSPHINCS (github.com/leanEthereum/leanVM, crates/lean_sphincs):
//! signatures of 7,740 bytes. scripts/build-native-references.ps1 copies this file into the crate's examples,
//! builds it with the reference's own lock file and runs it; it prints "operation,microseconds" lines. The
//! reference uses one thread, and its signing builds the top tree again for every signature.
//!
//! Argument: optionally a folder to write test vectors into: keys and signatures of the reference for the tests
//! of this library.

use std::fmt::Write as _;
use std::time::Instant;

use lean_sphincs::{key_gen, sign, verify};

/// Repeatable bytes (SplitMix64): the vectors stay the same from run to run.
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

fn main() {
    let vectors = std::env::args().nth(1);
    let mut stream = Stream(2026);
    let seed = stream.bytes();

    let mut best = f64::MAX;
    for _ in 0..21 {
        let start = Instant::now();
        std::hint::black_box(key_gen(std::hint::black_box(&seed)));
        best = best.min(start.elapsed().as_secs_f64());
    }
    let pk = key_gen(&seed);
    println!("keygen,{:.3}", best * 1e6);

    const COUNT: usize = 64;
    let messages: Vec<[u8; 32]> = (0..COUNT).map(|_| stream.bytes()).collect();
    let mut best = f64::MAX;
    let mut signatures = Vec::new();
    for _ in 0..5 {
        let start = Instant::now();
        let made: Vec<_> = (0..COUNT).map(|i| sign(&seed, &messages[i])).collect();
        best = best.min(start.elapsed().as_secs_f64() / COUNT as f64);
        signatures = made;
    }
    println!("sign (average over {} messages),{:.3}", COUNT, best * 1e6);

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
        for n in 1..=3 {
            let (seed, message) = (stream.bytes(), stream.bytes());
            let (pk, signature) = (key_gen(&seed), sign(&seed, &message));
            assert!(verify(&pk, &message, &signature));
            let text = format!(
                "skseed = {}\nmessage = {}\npublickey = {}\nsignature = {}\n",
                hex(&seed),
                hex(&message),
                hex(&pk.to_bytes()),
                hex(&signature.to_bytes())
            );
            std::fs::write(format!("{folder}/LeanSphincsRustVector{n}.txt"), text).expect("writing a vector");
        }
    }
}
