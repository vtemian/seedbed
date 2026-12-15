use std::env;
use std::fs;
use std::hint::black_box;
use std::io::{self, BufRead};
use std::time::{Duration, Instant};

use seedbed_python::{check, parse, parse_checked, tokenize};

struct Source {
    path: String,
    bytes: Vec<u8>,
}

fn accepted(path: String) -> Option<Source> {
    let bytes = fs::read(&path).ok()?;
    let tokens = tokenize(&bytes).ok()?;
    parse_checked(&bytes, &tokens).ok()?;
    Some(Source { path, bytes })
}

fn time_tokenize(sources: &[Source]) -> Duration {
    let mut total = Duration::ZERO;
    for source in sources {
        let started = Instant::now();
        let tokens = tokenize(&source.bytes);
        drop(black_box(tokens));
        total += started.elapsed();
    }
    total
}

fn time_parse(sources: &[Source]) -> Duration {
    let mut total = Duration::ZERO;
    for source in sources {
        let Ok(tokens) = tokenize(&source.bytes) else {
            continue;
        };
        let started = Instant::now();
        let tree = parse(&source.bytes, &tokens);
        drop(black_box(tree));
        total += started.elapsed();
    }
    total
}

fn time_check(sources: &[Source]) -> Duration {
    let mut total = Duration::ZERO;
    for source in sources {
        let Ok(tokens) = tokenize(&source.bytes) else {
            continue;
        };
        let Ok(tree) = parse(&source.bytes, &tokens) else {
            continue;
        };
        let started = Instant::now();
        let verdict = check(&source.bytes, &tokens, &tree);
        total += started.elapsed();
        let _ = black_box(verdict);
    }
    total
}

fn time_whole(sources: &[Source]) -> Duration {
    let mut total = Duration::ZERO;
    for source in sources {
        let started = Instant::now();
        if let Ok(tokens) = tokenize(&source.bytes) {
            let tree = parse_checked(&source.bytes, &tokens);
            drop(black_box(tree));
        }
        total += started.elapsed();
    }
    total
}

fn token_count(sources: &[Source]) -> usize {
    sources
        .iter()
        .filter_map(|source| tokenize(&source.bytes).ok())
        .map(|tokens| tokens.len())
        .sum()
}

#[expect(clippy::print_stdout, reason = "this example exists to print timings")]
fn main() {
    let repetitions = env::args()
        .nth(1)
        .and_then(|text| text.parse::<u32>().ok())
        .unwrap_or(5);
    let paths: Vec<String> = io::stdin().lock().lines().map_while(Result::ok).collect();
    let sources: Vec<Source> = paths.into_iter().filter_map(accepted).collect();
    for source in &sources {
        println!("accepted\t{}", source.path);
    }
    let bytes: usize = sources.iter().map(|source| source.bytes.len()).sum();
    println!("files\t{}", sources.len());
    println!("bytes\t{bytes}");
    println!("tokens\t{}", token_count(&sources));
    for _ in 0..repetitions {
        println!(
            "rep\t{}\t{}\t{}\t{}",
            time_tokenize(&sources).as_nanos(),
            time_parse(&sources).as_nanos(),
            time_check(&sources).as_nanos(),
            time_whole(&sources).as_nanos()
        );
    }
}
