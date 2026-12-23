use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::path::PathBuf;
use std::slice::Iter;

use seedbed_rules::{Check, Diagnostic, Rule, all};

use crate::baseline::{self, Baseline, Found};
use crate::failure::Failure;
use crate::output::{self, Format};
use crate::project::{Analysis, analyse};
use crate::{Session, Status};

const USAGE: &str = "usage:
  seedbed check [paths]      findings not in the baseline
  seedbed survey             every rule, baseline ignored, counts per rule
  seedbed baseline           record the findings of rules not yet recorded
  seedbed list               every rule with its origin and summary
  seedbed explain <rule>     summary, advice, origin

  --format text|json         check and survey
  --rows                     survey: print the findings too
  --force                    baseline: record every rule again
  --help
";

pub(crate) struct Answer {
    pub(crate) out: String,
    pub(crate) err: String,
    pub(crate) status: Status,
}

#[derive(Default)]
struct Flags {
    format: Option<Format>,
    rows: bool,
    force: bool,
    help: bool,
    words: Vec<OsString>,
}

enum Command {
    Help,
    List,
    Explain(String),
    Check { paths: Vec<PathBuf>, format: Format },
    Survey { rows: bool, format: Format },
    Baseline { force: bool },
}

pub(crate) fn answer(
    session: &Session<'_>,
    extra_rules: &[&'static Rule],
) -> Result<Answer, Failure> {
    let command = parse(session.arguments)?;
    let rules = registered(extra_rules)?;
    match command {
        Command::Help => Ok(printed(USAGE.to_owned())),
        Command::List => Ok(printed(output::list(&rules))),
        Command::Explain(rule) => explain(&rules, &rule),
        Command::Check { paths, format } => {
            check(session, &analyse(session.folder, &rules, &paths)?, format)
        }
        Command::Survey { rows, format } => {
            Ok(survey(&analyse(session.folder, &rules, &[])?, rows, format))
        }
        Command::Baseline { force } => record(&analyse(session.folder, &rules, &[])?, force),
    }
}

fn printed(out: String) -> Answer {
    Answer {
        out,
        err: String::new(),
        status: Status::Clean,
    }
}

fn registered(extra_rules: &[&'static Rule]) -> Result<Vec<&'static Rule>, Failure> {
    let rules: Vec<&'static Rule> = all().iter().chain(extra_rules).copied().collect();
    let mut names = BTreeSet::new();
    match rules.iter().find(|rule| !names.insert(rule.name)) {
        Some(rule) => Err(Failure(format!(
            "two rules are registered as `{}`",
            rule.name
        ))),
        None => Ok(rules),
    }
}

fn flags(arguments: &[OsString]) -> Result<Flags, Failure> {
    let mut flags = Flags::default();
    let mut rest = arguments.iter();
    while let Some(argument) = rest.next() {
        match argument.to_str() {
            Some("--") => flags.words.extend(rest.by_ref().cloned()),
            Some("--help" | "-h") => flags.help = true,
            Some("--rows") => flags.rows = true,
            Some("--force") => flags.force = true,
            Some("--format") => flags.format = Some(format_after(&mut rest)?),
            Some(flag) if flag.starts_with('-') => {
                return Err(Failure(format!("no flag `{flag}`")));
            }
            Some(_) | None => flags.words.push(argument.clone()),
        }
    }
    Ok(flags)
}

fn format_after(rest: &mut Iter<'_, OsString>) -> Result<Format, Failure> {
    match rest.next().and_then(|value| value.to_str()) {
        Some("text") => Ok(Format::Text),
        Some("json") => Ok(Format::Json),
        Some(_) | None => Err(Failure("`--format` takes `text` or `json`".to_owned())),
    }
}

fn parse(arguments: &[OsString]) -> Result<Command, Failure> {
    let flags = flags(arguments)?;
    if flags.help {
        return Ok(Command::Help);
    }
    let Some((name, operands)) = flags.words.split_first() else {
        return Err(Failure(format!("no command\n{USAGE}")));
    };
    let name = name.to_string_lossy();
    let format = flags.format.unwrap_or(Format::Text);
    let command = match name.as_ref() {
        "list" => Command::List,
        "explain" => return explanation(&flags, operands),
        "check" => Command::Check {
            paths: operands.iter().map(PathBuf::from).collect(),
            format,
        },
        "survey" => Command::Survey {
            rows: flags.rows,
            format,
        },
        "baseline" => Command::Baseline { force: flags.force },
        other => return Err(Failure(format!("no command `{other}`\n{USAGE}"))),
    };
    takes(&name, &flags)?;
    if !operands.is_empty() && name != "check" {
        return Err(Failure(format!("`{name}` takes no path")));
    }
    Ok(command)
}

fn takes(name: &str, flags: &Flags) -> Result<(), Failure> {
    let refused = [
        ("--format", flags.format.is_some(), &["check", "survey"][..]),
        ("--rows", flags.rows, &["survey"]),
        ("--force", flags.force, &["baseline"]),
    ];
    match refused
        .iter()
        .find(|(_, given, commands)| *given && !commands.contains(&name))
    {
        Some((flag, _, _)) => Err(Failure(format!("`{name}` takes no `{flag}`"))),
        None => Ok(()),
    }
}

fn explanation(flags: &Flags, operands: &[OsString]) -> Result<Command, Failure> {
    takes("explain", flags)?;
    match operands {
        [rule] => Ok(Command::Explain(rule.to_string_lossy().into_owned())),
        [..] => Err(Failure("explain takes one rule".to_owned())),
    }
}

fn explain(rules: &[&'static Rule], wanted: &str) -> Result<Answer, Failure> {
    let rule = rules
        .iter()
        .find(|rule| rule.name == wanted)
        .or_else(|| {
            rules
                .iter()
                .find(|rule| output::code(rule.origin) == Some(wanted))
        })
        .ok_or_else(|| Failure(format!("no rule is named `{wanted}`")))?;
    Ok(printed(output::explanation(rule)))
}

fn check(session: &Session<'_>, analysis: &Analysis, format: Format) -> Result<Answer, Failure> {
    let recorded = baseline::read(&analysis.root, &analysis.rules)?;
    let found = Found::of(analysis);
    let lowered = recorded.lowered(&found, analysis);
    let fresh: Vec<&Diagnostic> = analysis
        .report
        .diagnostics
        .iter()
        .filter(|diagnostic| {
            !analysis.records(diagnostic)
                || found.count(&analysis.report, diagnostic)
                    > recorded.allows(&analysis.report, diagnostic)
        })
        .collect();
    let mut err = String::new();
    if analysis.partial {
        err.push_str("seedbed: only the named paths were read: project rules and unused allow entries are skipped\n");
    }
    err.push_str(&output::advice(&fresh, &analysis.rules, &lowered));
    let gone = recorded.gone(&lowered);
    let stale = !gone.is_empty() && session.ci;
    if stale {
        err.push_str("seedbed: the baseline allows findings that are gone; run `seedbed baseline` and commit seedbed/baseline.json\n");
        err.push_str(&gone);
    } else if !gone.is_empty() {
        baseline::write(&analysis.root, &lowered)?;
        err.push_str(
            "seedbed: findings were fixed, so seedbed/baseline.json now allows fewer; commit it\n",
        );
    }
    let clean = fresh.is_empty() && !stale;
    if clean {
        err.push_str(&nothing_new(&lowered));
    }
    Ok(Answer {
        out: output::findings(analysis, &fresh, format),
        err,
        status: status(clean),
    })
}

fn nothing_new(baseline: &Baseline) -> String {
    format!(
        "seedbed: nothing new ({} in the baseline)\n",
        baseline.total()
    )
}

fn status(clean: bool) -> Status {
    if clean {
        Status::Clean
    } else {
        Status::Findings
    }
}

fn survey(analysis: &Analysis, rows: bool, format: Format) -> Answer {
    let report = &analysis.report;
    if format == Format::Json {
        let every: Vec<&Diagnostic> = report.diagnostics.iter().collect();
        return printed(output::findings(analysis, &every, format));
    }
    let mut by_rule: BTreeMap<&str, Vec<&Diagnostic>> = analysis
        .rules
        .iter()
        .map(|rule| (rule.name, Vec::new()))
        .collect();
    for diagnostic in &report.diagnostics {
        by_rule.entry(diagnostic.rule).or_default().push(diagnostic);
    }
    printed(output::counts(report, by_rule, rows))
}

fn record(analysis: &Analysis, force: bool) -> Result<Answer, Failure> {
    let recorded = baseline::read(&analysis.root, &analysis.rules)?;
    let found = Found::of(analysis);
    let mut next = recorded.lowered(&found, analysis);
    let mut out = String::new();
    for rule in &analysis.rules {
        if matches!(rule.check, Check::Refused(_)) {
            continue;
        }
        let line = if force || !recorded.has(rule.name) {
            next.record(rule, &found, analysis);
            format!("{}: {} recorded\n", rule.name, next.sum(rule.name))
        } else {
            let allowed = next.sum(rule.name);
            format!("{}: already recorded, {allowed} allowed\n", rule.name)
        };
        out.push_str(&line);
    }
    baseline::write(&analysis.root, &next)?;
    Ok(unrecordable(analysis, out))
}

fn unrecordable(analysis: &Analysis, mut out: String) -> Answer {
    let left: Vec<&Diagnostic> = analysis
        .report
        .diagnostics
        .iter()
        .filter(|found| !analysis.records(found))
        .collect();
    out.push_str(&output::findings(analysis, &left, Format::Text));
    let err = left
        .iter()
        .map(|found| why_not(found))
        .collect::<BTreeSet<_>>();
    Answer {
        out,
        err: err.into_iter().collect(),
        status: status(left.is_empty()),
    }
}

fn why_not(found: &Diagnostic) -> String {
    if found.position.line == 0 {
        return "seedbed: a faulty allow entry cannot be recorded: fix it in pyproject.toml\n"
            .to_owned();
    }
    format!(
        "seedbed: {} cannot be recorded: fix the file or exclude it\n",
        found.rule
    )
}
