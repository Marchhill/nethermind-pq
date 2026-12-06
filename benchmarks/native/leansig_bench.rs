//! Times the Rust reference implementation of leanSig (github.com/leanEthereum/leanSig, on Plonky3) with the
//! production parameters of the lean specification: lifetime 2^32, 46 chains of 8 positions, target sum 200.
//! scripts/build-native-references.ps1 copies this file into the reference's src/bin, builds it with the
//! reference's own lock file and runs it; it prints "operation,microseconds" lines.
//!
//! The number of threads is what rayon uses: all processors, or RAYON_NUM_THREADS.

use std::time::Instant;

use leansig::MESSAGE_LENGTH;
use leansig::signature::generalized_xmss::instantiations_aborting::lifetime_2_to_the_32::SIGAbortingTargetSumLifetime32Dim46Base8 as Scheme;
use leansig::signature::{SignatureScheme, SignatureSchemeSecretKey};
use rand::RngExt;

fn main() {
    let mut rng = rand::rng();
    // The smallest key: two bottom trees of 65,536 epochs.
    let epochs: usize = 1 << 17;
    let rounds: usize = std::env::args().nth(1).and_then(|s| s.parse().ok()).unwrap_or(3);

    let mut best = f64::MAX;
    let mut keys = None;
    for _ in 0..rounds {
        let start = Instant::now();
        let pair = Scheme::key_gen(&mut rng, 0, epochs);
        best = best.min(start.elapsed().as_secs_f64());
        keys = Some(pair);
    }
    let (pk, sk) = keys.unwrap();
    println!("keygen {} epochs,{:.3}", epochs, best * 1e6);

    const COUNT: usize = 256;
    let first = sk.get_prepared_interval().start as u32;
    let messages: Vec<[u8; MESSAGE_LENGTH]> = (0..COUNT).map(|_| rng.random()).collect();

    let mut signatures = Vec::new();
    let mut best = f64::MAX;
    for _ in 0..5 {
        let start = Instant::now();
        let made: Vec<_> = (0..COUNT)
            .map(|i| Scheme::sign(&sk, first + i as u32, &messages[i]).expect("signing"))
            .collect();
        best = best.min(start.elapsed().as_secs_f64() / COUNT as f64);
        signatures = made;
    }
    println!("sign (average over {} messages),{:.3}", COUNT, best * 1e6);

    let mut best = f64::MAX;
    for _ in 0..21 {
        let start = Instant::now();
        let mut valid = true;
        for i in 0..COUNT {
            valid &= Scheme::verify(&pk, first + i as u32, &messages[i], &signatures[i]);
        }
        assert!(valid, "a signature of the reference did not verify");
        best = best.min(start.elapsed().as_secs_f64() / COUNT as f64);
    }
    println!("verify (average over {} signatures),{:.3}", COUNT, best * 1e6);
}
