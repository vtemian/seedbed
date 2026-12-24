use std::io::{self, Write};

use seedbed_typescript::full::file::FileKind;
use seedbed_typescript::full::file_name::of_name;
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
            Some("issues") => {
                let all = issues(&bytes);
                assert_eq!(
                    first(&bytes).map(project),
                    all.first().copied().map(project)
                );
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
