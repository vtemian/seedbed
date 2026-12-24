use std::io::{self, Write};

use seedbed_typescript::Span;
use seedbed_typescript::full::file::FileKind;
use seedbed_typescript::full::file_name::of_name;
use seedbed_typescript::full::pragma::entry::{Amd, Pragma, Reference, Resolution, parse_pragma};
use seedbed_typescript::full::pragma::{PragmaIssue, first, issues};

fn kind(bytes: &[u8]) -> &'static str {
    match of_name(bytes) {
        Some(FileKind::Ts) => "ts",
        Some(FileKind::Tsx) => "tsx",
        Some(FileKind::Mts) => "mts",
        Some(FileKind::Cts) => "cts",
        Some(FileKind::Dts) => "dts",
        Some(FileKind::Dmts) => "dmts",
        Some(FileKind::Dcts) => "dcts",
        None => "-",
    }
}

fn project(issue: PragmaIssue) -> (u16, (usize, usize)) {
    let (code, span) = match issue {
        PragmaIssue::InvalidReference(s) => (1084, s),
        PragmaIssue::InvalidMode(s) => (1453, s),
        PragmaIssue::DuplicateModule(s) => (2458, s),
    };
    (code, (span.start, span.stop))
}

fn span(s: Span) -> String {
    format!("[{},{}]", s.start, s.stop)
}

fn reference(value: Reference) -> String {
    match value {
        Reference::NoDefaultLib => String::from(r#"["no_default_lib"]"#),
        Reference::Invalid => String::from(r#"["invalid"]"#),
        Reference::Types(s, mode, keep) => {
            let label = match mode {
                Resolution::Absent => "absent",
                Resolution::Import => "import",
                Resolution::Require => "require",
                Resolution::Invalid => "invalid",
            };
            format!(r#"["types",{},"{label}",{keep}]"#, span(s))
        }
        Reference::Lib(s, keep) => format!(r#"["lib",{},{keep}]"#, span(s)),
        Reference::Path(s, keep) => format!(r#"["path",{},{keep}]"#, span(s)),
    }
}

fn single(src: &[u8]) -> String {
    let (range, value) = match parse_pragma(src) {
        None => return String::from("null"),
        Some(Pragma::Reference(range, value)) => (range, reference(value)),
        Some(Pragma::Amd(range, Amd::Module(key))) => {
            (range, format!(r#"["module",{}]"#, span(key)))
        }
        Some(Pragma::Amd(range, Amd::Dependency(path, key))) => {
            let alias = key.map_or_else(|| String::from("null"), span);
            (range, format!(r#"["dependency",{},{alias}]"#, span(path)))
        }
    };
    format!("[{},{value}]", span(range))
}

pub(super) fn rows() -> io::Result<()> {
    let mut output = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lines() {
        let line = line?;
        let mut fields = line.split(' ');
        let operation = fields.next();
        let bytes = fields
            .map(super::decimal)
            .collect::<io::Result<Vec<u8>>>()?;
        match operation {
            Some("kind") => writeln!(output, "{}", kind(&bytes))?,
            Some("single") => writeln!(output, "{}", single(&bytes))?,
            Some("issues") => {
                let all = issues(&bytes);
                if first(&bytes).map(project) != all.first().copied().map(project) {
                    return Err(io::Error::other("inconsistent first pragma diagnostic"));
                }
                let values: Vec<_> = all
                    .into_iter()
                    .map(project)
                    .map(|(code, (lo, hi))| format!("[{code},[{lo},{hi}]]"))
                    .collect();
                writeln!(output, "[{}]", values.join(","))?;
            }
            _ => return Err(io::ErrorKind::InvalidData.into()),
        }
    }
    output.flush()
}
