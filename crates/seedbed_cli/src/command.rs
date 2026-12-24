use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::path::PathBuf;
use std::time::Instant;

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
  --timings                  check: print the time each stage took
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
    switches: BTreeSet<Switch>,
    words: Vec<OsString>,
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Switch {
    Help,
    Rows,
    Timings,
    Force,
}

impl Flags {
    fn has(&self, switch: Switch) -> bool {
        self.switches.contains(&switch)
    }
}

enum Command {
    Help,
    List,
    Explain(String),
    Check {
        paths: Vec<PathBuf>,
        format: Format,
        timings: bool,
    },
    Survey {
        rows: bool,
        format: Format,
    },
    Baseline {
        force: bool,
    },
}

pub(crate) fn answer(
    session: &Session<'_>,
    extra_rules: &[&'static Rule],
) -> Result<Answer, Failure> {
    let started = Instant::now();
    let command = parse(session.arguments)?;
    let rules = registered(extra_rules)?;
    match command {
        Command::Help => Ok(printed(USAGE.to_owned())),
        Command::List => Ok(printed(output::list(&rules))),
        Command::Explain(rule) => explain(&rules, &rule),
        Command::Check {
            paths,
            format,
            timings,
        } => {
            let analysis = analyse(session.folder, &rules, &paths)?;
            let mut answer = check(session, &analysis, format)?;
            if timings {
                let spent = output::timings(&analysis, started.elapsed());
                answer.err.push_str(&spent);
            }
            Ok(answer)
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
        Some(rule) => Err(Failure::new(&format!(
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
            Some("--help" | "-h") => _ = flags.switches.insert(Switch::Help),
            Some("--rows") => _ = flags.switches.insert(Switch::Rows),
            Some("--timings") => _ = flags.switches.insert(Switch::Timings),
            Some("--force") => _ = flags.switches.insert(Switch::Force),
            Some("--format") => {
                flags.format = Some(format_of(rest.next().and_then(|value| value.to_str()))?);
            }
            Some(flag) if flag.starts_with("--format=") => {
                flags.format = Some(format_of(flag.strip_prefix("--format="))?);
            }
            Some(flag) if flag.starts_with('-') => {
                return Err(Failure::new(&format!("no flag `{flag}`")));
            }
            Some(_) | None => flags.words.push(argument.clone()),
        }
    }
    Ok(flags)
}

fn format_of(value: Option<&str>) -> Result<Format, Failure> {
    match value {
        Some("text") => Ok(Format::Text),
        Some("json") => Ok(Format::Json),
        Some(_) | None => Err(Failure::new("`--format` takes `text` or `json`")),
    }
}

fn parse(arguments: &[OsString]) -> Result<Command, Failure> {
    let flags = flags(arguments)?;
    if flags.has(Switch::Help) {
        return Ok(Command::Help);
    }
    let Some((name, operands)) = flags.words.split_first() else {
        return Err(Failure::new("no command").followed_by(USAGE));
    };
    let name = name.to_string_lossy();
    let format = flags.format.unwrap_or(Format::Text);
    let command = match name.as_ref() {
        "list" => Command::List,
        "explain" => return explanation(&flags, operands),
        "check" => Command::Check {
            paths: operands.iter().map(PathBuf::from).collect(),
            format,
            timings: flags.has(Switch::Timings),
        },
        "survey" => Command::Survey {
            rows: flags.has(Switch::Rows),
            format,
        },
        "baseline" => Command::Baseline {
            force: flags.has(Switch::Force),
        },
        other => {
            return Err(Failure::new(&format!("no command `{other}`")).followed_by(USAGE));
        }
    };
    takes(&name, &flags)?;
    if !operands.is_empty() && name != "check" {
        return Err(Failure::new(&format!("`{name}` takes no path")));
    }
    Ok(command)
}

fn takes(name: &str, flags: &Flags) -> Result<(), Failure> {
    let refused = [
        ("--format", flags.format.is_some(), &["check", "survey"][..]),
        ("--rows", flags.has(Switch::Rows), &["survey"]),
        ("--timings", flags.has(Switch::Timings), &["check"]),
        ("--force", flags.has(Switch::Force), &["baseline"]),
    ];
    match refused
        .iter()
        .find(|(_, given, commands)| *given && !commands.contains(&name))
    {
        Some((flag, _, _)) => Err(Failure::new(&format!("`{name}` takes no `{flag}`"))),
        None => Ok(()),
    }
}

fn explanation(flags: &Flags, operands: &[OsString]) -> Result<Command, Failure> {
    takes("explain", flags)?;
    match operands {
        [rule] => Ok(Command::Explain(rule.to_string_lossy().into_owned())),
        [..] => Err(Failure::new("explain takes one rule")),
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
        .ok_or_else(|| Failure::new(&format!("no rule is named `{wanted}`")))?;
    Ok(printed(output::explanation(rule)))
}

#[derive(Default)]
struct Settled {
    err: String,
    stale: bool,
    unwritten: bool,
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
    let mut err = analysis.skipped.concat();
    if analysis.partial {
        err.push_str("seedbed: only the named paths were read: project checks and unused allow entries are skipped\n");
    }
    err.push_str(skipped_project_rules(analysis));
    err.push_str(&unknown(&recorded, analysis));
    let counts = new_counts(analysis, &fresh, &found, &recorded);
    err.push_str(&output::advice(&counts, &analysis.rules, &recorded));
    let new_findings = fresh.iter().any(|diagnostic| analysis.records(diagnostic));
    let settled = if new_findings {
        Settled::default()
    } else {
        settle(session, analysis, &recorded, &lowered)
    };
    err.push_str(&settled.err);
    let clean = fresh.is_empty() && !settled.stale;
    if clean && !settled.unwritten {
        err.push_str(&nothing_new(&lowered, analysis));
    }
    let status = if settled.unwritten {
        Status::Failed
    } else {
        status(clean)
    };
    Ok(Answer {
        out: output::findings(analysis, &fresh, format),
        err,
        status,
    })
}

fn new_counts<'run>(
    analysis: &Analysis,
    fresh: &[&'run Diagnostic],
    found: &Found,
    recorded: &Baseline,
) -> BTreeMap<&'run str, u64> {
    let report = &analysis.report;
    let mut counts: BTreeMap<&str, u64> = BTreeMap::new();
    let mut counted = BTreeSet::new();
    for diagnostic in fresh.iter().filter(|one| !one.fault) {
        let new = if !analysis.records(diagnostic) {
            1
        } else if counted.insert((
            diagnostic.rule,
            report.path(diagnostic.path),
            diagnostic.message.as_str(),
        )) {
            let allowed = recorded.allows(report, diagnostic);
            found.count(report, diagnostic).saturating_sub(allowed)
        } else {
            continue;
        };
        let count = counts.entry(diagnostic.rule).or_default();
        *count = count.saturating_add(new);
    }
    counts
}

fn settle(
    session: &Session<'_>,
    analysis: &Analysis,
    recorded: &Baseline,
    lowered: &Baseline,
) -> Settled {
    let gone = recorded.gone(lowered);
    let mut settled = Settled::default();
    if gone.is_empty() {
        return settled;
    }
    if session.ci {
        settled.stale = true;
        settled.err.push_str("seedbed: the baseline allows findings that are gone; run `seedbed baseline` and commit seedbed/baseline.json\n");
        settled.err.push_str(&gone);
        return settled;
    }
    match baseline::write(&analysis.root, lowered) {
        Ok(()) => settled.err.push_str(
            "seedbed: findings were fixed, so seedbed/baseline.json now allows fewer; commit it\n",
        ),
        Err(failure) => {
            settled.unwritten = true;
            settled.err = format!("seedbed: {failure}\n");
        }
    }
    settled
}

fn skipped_project_rules(analysis: &Analysis) -> &'static str {
    if analysis.partial || !analysis.misses_project_rules() {
        return "";
    }
    "seedbed: a file was refused, so project checks are skipped and their counts are kept\n"
}

fn unknown(recorded: &Baseline, analysis: &Analysis) -> String {
    let names = recorded.unknown(&analysis.rules);
    if names.is_empty() {
        return String::new();
    }
    let names: Vec<String> = names.into_iter().map(output::on_one_line).collect();
    format!(
        "seedbed: the baseline holds rules this binary does not know, kept as they are: {}\n",
        names.join(", ")
    )
}

fn nothing_new(baseline: &Baseline, analysis: &Analysis) -> String {
    format!(
        "seedbed: nothing new ({} in the baseline)\n",
        baseline.total(&analysis.rules)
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
    Answer {
        err: skipped_project_rules(analysis).to_owned(),
        ..surveyed(analysis, rows, format)
    }
}

fn surveyed(analysis: &Analysis, rows: bool, format: Format) -> Answer {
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
        let skipped = analysis.misses_project_rules() && matches!(rule.check, Check::Project(_));
        let line = if skipped {
            format!("{}: not recorded, a file was refused\n", rule.name)
        } else if force || !recorded.has(rule.name) {
            next.record(rule, &found, analysis);
            format!("{}: {} recorded\n", rule.name, next.sum(rule.name))
        } else {
            let allowed = next.sum(rule.name);
            format!("{}: already recorded, {allowed} allowed\n", rule.name)
        };
        out.push_str(&line);
    }
    baseline::write(&analysis.root, &next)?;
    let mut answer = unrecordable(analysis, out);
    answer.err.insert_str(0, &unknown(&recorded, analysis));
    answer.err.insert_str(0, skipped_project_rules(analysis));
    Ok(answer)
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
    if found.fault {
        return "seedbed: a faulty allow entry cannot be recorded: fix it in pyproject.toml\n"
            .to_owned();
    }
    format!(
        "seedbed: {} cannot be recorded: fix the file or exclude it\n",
        found.rule
    )
}
