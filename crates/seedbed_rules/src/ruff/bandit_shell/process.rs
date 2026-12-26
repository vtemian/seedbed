use seedbed_python::{Expr, NodeId, NodeKind};
use seedbed_python_ast::{Ast, Constant, NodeType};
use seedbed_python_semantic::Root;

use crate::diagnostic::Diagnostics;
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::sites::{self, Site};
use crate::ruff::{constant_values, own_names, truthiness};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const SUBPROCESS_POPEN_WITH_SHELL: Rule = Rule {
    name: "subprocess-popen-with-shell-equals-true",
    summary: "a subprocess started with a shell",
    advice: "pass a list of arguments without shell",
    origin: Origin::Ruff("S602"),
    exempt_roles: &[],
    check: Check::File(popen_with_shell),
};

pub(super) const SUBPROCESS_WITHOUT_SHELL: Rule = Rule {
    name: "subprocess-without-shell-equals-true",
    summary: "a subprocess started with input that may be untrusted",
    advice: "check where the command comes from",
    origin: Origin::Ruff("S603"),
    exempt_roles: &[],
    check: Check::File(without_shell),
};

pub(super) const CALL_WITH_SHELL: Rule = Rule {
    name: "call-with-shell-equals-true",
    summary: "a call with a truthy shell argument",
    advice: "drop the shell argument",
    origin: Origin::Ruff("S604"),
    exempt_roles: &[],
    check: Check::File(call_with_shell),
};

pub(super) const START_PROCESS_WITH_A_SHELL: Rule = Rule {
    name: "start-process-with-a-shell",
    summary: "a process started with a shell",
    advice: "use subprocess with a list of arguments",
    origin: Origin::Ruff("S605"),
    exempt_roles: &[],
    check: Check::File(with_a_shell),
};

pub(super) const START_PROCESS_WITH_NO_SHELL: Rule = Rule {
    name: "start-process-with-no-shell",
    summary: "a process started through os without a shell",
    advice: "use subprocess",
    origin: Origin::Ruff("S606"),
    exempt_roles: &[],
    check: Check::File(with_no_shell),
};

pub(super) const START_PROCESS_WITH_PARTIAL_PATH: Rule = Rule {
    name: "start-process-with-partial-path",
    summary: "a process started by a partial executable path",
    advice: "use the full path of the executable",
    origin: Origin::Ruff("S607"),
    exempt_roles: &[],
    check: Check::File(partial_path),
};

pub(super) const UNIX_COMMAND_WILDCARD_INJECTION: Rule = Rule {
    name: "unix-command-wildcard-injection",
    summary: "a wildcard in a command run by a shell",
    advice: "name the files explicitly",
    origin: Origin::Ruff("S609"),
    exempt_roles: &[],
    check: Check::File(wildcard),
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Subprocess,
    Shell,
    NoShell,
}

struct Process<'file> {
    site: Site<'file>,
    call: Call<'file>,
    kind: Kind,
    command: Option<NodeId>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Truth {
    True,
    Truthy,
    NotTruthy,
}

fn popen_with_shell(file: &FileContext<'_>, found: &mut Diagnostics) {
    for process in processes(file) {
        if process.kind != Kind::Subprocess || process.command.is_none() {
            continue;
        }
        let exactness = match shell(file, process.site, process.call) {
            Truth::True => "`shell=True`",
            Truth::Truthy => "truthy `shell`",
            Truth::NotTruthy => continue,
        };
        let message = format!("`subprocess` call with {exactness} identified");
        process.report(file, found, process.call.func, &message);
    }
}

fn without_shell(file: &FileContext<'_>, found: &mut Diagnostics) {
    for process in processes(file) {
        let Some(command) = process.command.filter(|_| process.kind == Kind::Subprocess) else {
            continue;
        };
        if shell(file, process.site, process.call) == Truth::NotTruthy
            && !is_trusted(file, process.site, command)
        {
            let message = "`subprocess` call: check for execution of untrusted input";
            process.report(file, found, process.call.func, message);
        }
    }
}

fn call_with_shell(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        if call.keyword("shell").is_none() || kind_of(file, site) == Some(Kind::Subprocess) {
            continue;
        }
        let exactness = match shell(file, site, call) {
            Truth::True => "`shell=True`",
            Truth::Truthy => "truthy `shell`",
            Truth::NotTruthy => continue,
        };
        let message = format!("function call with {exactness} parameter identified");
        found.push_range(&file.place, site.range(call.func), message);
    }
}

fn with_a_shell(file: &FileContext<'_>, found: &mut Diagnostics) {
    for process in processes(file) {
        let Some(command) = process.command.filter(|_| process.kind == Kind::Shell) else {
            continue;
        };
        let message = if constant_values::text(process.site.ast, command).is_some() {
            "starting a process with a shell: seems safe, but may change"
        } else {
            "starting a process with a shell, possible injection"
        };
        process.report(file, found, process.call.func, message);
    }
}

fn with_no_shell(file: &FileContext<'_>, found: &mut Diagnostics) {
    for process in processes(file) {
        if process.kind == Kind::NoShell {
            let message = "starting a process without a shell";
            process.report(file, found, process.call.func, message);
        }
    }
}

fn partial_path(file: &FileContext<'_>, found: &mut Diagnostics) {
    for process in processes(file) {
        let Some(command) = process.command else {
            continue;
        };
        if is_partial_path(process.site.ast, command) {
            let message = "starting a process with a partial executable path";
            process.report(file, found, command, message);
        }
    }
}

fn wildcard(file: &FileContext<'_>, found: &mut Diagnostics) {
    for process in processes(file) {
        let Some(command) = process.command else {
            continue;
        };
        let has_shell = process.kind == Kind::Shell
            || process.kind == Kind::Subprocess
                && shell(file, process.site, process.call) != Truth::NotTruthy;
        if has_shell && is_wildcard_command(process.site.ast, command) {
            let message = "possible wildcard injection in call due to `*` usage";
            process.report(file, found, command, message);
        }
    }
}

impl Process<'_> {
    fn report(&self, file: &FileContext<'_>, found: &mut Diagnostics, node: NodeId, message: &str) {
        found.push_range(&file.place, self.site.range(node), message.to_owned());
    }
}

fn processes<'file>(file: &'file FileContext<'file>) -> impl Iterator<Item = Process<'file>> {
    sites::of_kind(file, NodeType::Call).filter_map(move |site| {
        let kind = kind_of(file, site)?;
        let call = call_arguments::call(site.ast, site.node)?;
        let first = call.args.first().copied();
        let command = match kind {
            Kind::Subprocess => call.argument("args", 0).or_else(|| {
                first.filter(|first| {
                    matches!(site.ast.kind(*first), NodeKind::Expr(Expr::Starred { .. }))
                })
            }),
            Kind::Shell | Kind::NoShell => first,
        };
        Some(Process {
            site,
            call,
            kind,
            command,
        })
    })
}

fn kind_of<'file>(file: &FileContext<'file>, site: Site<'file>) -> Option<Kind> {
    let name = own_names::callee(file, site).filter(|name| name.root == Root::Absolute)?;
    let (module, function) = name.path.split_once('.')?;
    match module {
        "os" => match function {
            "execl" | "execle" | "execlp" | "execlpe" | "execv" | "execve" | "execvp"
            | "execvpe" | "spawnl" | "spawnle" | "spawnlp" | "spawnlpe" | "spawnv" | "spawnve"
            | "spawnvp" | "spawnvpe" | "startfile" => Some(Kind::NoShell),
            "system" | "popen" | "popen2" | "popen3" | "popen4" => Some(Kind::Shell),
            _ => None,
        },
        "subprocess" => match function {
            "Popen" | "call" | "check_call" | "check_output" | "run" => Some(Kind::Subprocess),
            "getoutput" | "getstatusoutput" => Some(Kind::Shell),
            _ => None,
        },
        "popen2" => matches!(
            function,
            "popen2" | "popen3" | "popen4" | "Popen3" | "Popen4"
        )
        .then_some(Kind::Shell),
        "commands" => matches!(function, "getoutput" | "getstatusoutput").then_some(Kind::Shell),
        _ => None,
    }
}

fn shell(file: &FileContext<'_>, site: Site<'_>, call: Call<'_>) -> Truth {
    call.keyword("shell")
        .map_or(Truth::NotTruthy, |(_, value)| {
            if matches!(site.ast.constant(value), Some(Constant::Bool(true))) {
                Truth::True
            } else if truthiness::of(file, site.place(value)) == Some(true) {
                Truth::Truthy
            } else {
                Truth::NotTruthy
            }
        })
}

fn is_trusted(file: &FileContext<'_>, site: Site<'_>, command: NodeId) -> bool {
    let mut node = command;
    while let NodeKind::Expr(Expr::NamedExpr { value, .. }) = site.ast.kind(node) {
        node = *value;
    }
    let is_trusted_element = |element: NodeId| {
        constant_values::text(site.ast, element).is_some()
            || site
                .name(file, element)
                .is_some_and(|name| name.is("sys.executable"))
    };
    if let NodeKind::Expr(Expr::List { elts, .. } | Expr::Tuple { elts, .. }) = site.ast.kind(node)
    {
        let mut elements = site.ast.list(*elts).iter();
        return elements.all(|element| is_trusted_element(*element));
    }
    is_trusted_element(node)
}

fn is_partial_path(ast: &Ast, command: NodeId) -> bool {
    let kind = ast.kind(command);
    let program = if let NodeKind::Expr(Expr::List { elts, .. } | Expr::Tuple { elts, .. }) = kind {
        ast.list(*elts).first().copied()
    } else {
        Some(command)
    };
    program
        .and_then(|program| constant_values::text(ast, program))
        .is_some_and(|text| !is_full_path(&text))
}

fn is_full_path(text: &str) -> bool {
    let mut characters = text.chars();
    let Some(first) = characters.next() else {
        return false;
    };
    matches!(first, '\\' | '/' | '.') || first.is_alphabetic() && characters.next() == Some(':')
}

fn is_wildcard_command(ast: &Ast, command: NodeId) -> bool {
    let parts = if let NodeKind::Expr(Expr::List { elts, .. }) = ast.kind(command) {
        ast.list(*elts)
    } else {
        std::slice::from_ref(&command)
    };
    let (mut has_star, mut has_program) = (false, false);
    for text in parts
        .iter()
        .filter_map(|part| constant_values::text(ast, *part))
    {
        has_star |= text.contains('*');
        has_program |= ["chown", "chmod", "tar", "rsync"]
            .iter()
            .any(|program| text.contains(program));
    }
    has_star && has_program
}
