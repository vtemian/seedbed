use std::env;
use std::fs;
use std::hint::black_box;
use std::io::{self, BufRead};
use std::time::{Duration, Instant};

use seedbed_typescript::ParseError;
use seedbed_typescript::full::checked::{self, Error};
use seedbed_typescript::full::file_name::of_name;
use seedbed_typescript::full::{self, FileError, FileKind, StageError};

struct Source {
    path: String,
    kind: FileKind,
    bytes: Vec<u8>,
}

struct Limits {
    depth: Option<usize>,
    nesting: usize,
}

impl Limits {
    fn depth(&self, source: &Source) -> usize {
        self.depth
            .or_else(|| full::sufficient_depth(source.bytes.len()))
            .unwrap_or(usize::MAX)
    }
}

fn verdict(source: &Source, limits: &Limits) -> String {
    match checked::read(
        &source.bytes,
        source.kind,
        limits.depth(source),
        limits.nesting,
    ) {
        Ok(_) => String::from("ok"),
        Err(Error::Violation(issue)) => {
            let span = issue.span;
            format!("check\t{}\t{}\t{}", issue.priority, span.start, span.stop)
        }
        Err(Error::File(FileError::Pragma(_))) => String::from("syntax\tpragma"),
        Err(Error::File(FileError::Parse(StageError::Parse(reason)))) => match reason {
            ParseError::Miss => String::from("syntax\tmiss"),
            ParseError::Lexical(_) => String::from("syntax\tlexical"),
            ParseError::SyntaxError { offset } => format!("syntax\t{offset}"),
            ParseError::Exhausted => String::from("limit\tdepth"),
            ParseError::TooLarge => String::from("limit\tsize"),
        },
        Err(Error::File(FileError::Parse(StageError::Pending(_)))) => String::from("pending"),
        Err(Error::Capacity) => String::from("limit\tnesting"),
    }
}

fn time_parse(sources: &[Source], limits: &Limits) -> Duration {
    let mut total = Duration::ZERO;
    for source in sources {
        let started = Instant::now();
        let file = full::parse_source_file(&source.bytes, source.kind, limits.depth(source));
        drop(black_box(file));
        total += started.elapsed();
    }
    total
}

fn time_checks(sources: &[Source], limits: &Limits) -> Duration {
    let mut total = Duration::ZERO;
    for source in sources {
        let Ok(file) = full::parse_source_file(&source.bytes, source.kind, limits.depth(source))
        else {
            continue;
        };
        let started = Instant::now();
        let answer = checked::run(&source.bytes, &file, limits.nesting);
        total += started.elapsed();
        let _ = black_box(answer);
    }
    total
}

fn time_whole(sources: &[Source], limits: &Limits) -> Duration {
    let mut total = Duration::ZERO;
    for source in sources {
        let started = Instant::now();
        let file = checked::read(
            &source.bytes,
            source.kind,
            limits.depth(source),
            limits.nesting,
        );
        drop(black_box(file));
        total += started.elapsed();
    }
    total
}

fn load(path: String) -> Option<Source> {
    let kind = of_name(path.as_bytes())?;
    let bytes = fs::read(&path).ok()?;
    Some(Source { path, kind, bytes })
}

#[expect(clippy::print_stdout, reason = "this example exists to print results")]
fn main() {
    let mut arguments = env::args().skip(1);
    let mut number = || arguments.next().and_then(|text| text.parse().ok());
    let repetitions: usize = number().unwrap_or(0);
    let limits = Limits {
        depth: number(),
        nesting: number().unwrap_or(usize::MAX),
    };
    let lines = io::stdin().lock().lines().map_while(Result::ok);
    let sources: Vec<Source> = lines.filter_map(load).collect();
    if repetitions == 0 {
        for source in &sources {
            let started = Instant::now();
            let answer = verdict(source, &limits);
            let micros = started.elapsed().as_micros();
            println!("{}\t{micros}\t{answer}", source.path);
        }
        return;
    }
    let accepted: Vec<Source> = sources
        .into_iter()
        .filter(|source| verdict(source, &limits) == "ok")
        .collect();
    for source in &accepted {
        println!("accepted\t{}", source.path);
    }
    for _ in 0..repetitions {
        println!(
            "rep\t{}\t{}\t{}",
            time_parse(&accepted, &limits).as_nanos(),
            time_checks(&accepted, &limits).as_nanos(),
            time_whole(&accepted, &limits).as_nanos()
        );
    }
}
