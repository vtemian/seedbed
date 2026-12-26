use seedbed_python::TextRange;
use seedbed_python_ast::NodeType;
use seedbed_python_semantic::{QualifiedName, Root};

use crate::diagnostic::Diagnostics;
use crate::ruff::bandit_config::{network, secrets, templates};
use crate::ruff::call_arguments::{self, Call};
use crate::ruff::own_names;
use crate::ruff::sites::{self, Site};
use crate::run::FileContext;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::ruff) enum Code {
    Autoescape,
    Mako,
    CertValidation,
    SnmpVersion,
    SnmpCryptography,
    HostKey,
    SslVersion,
    SslNoVersion,
    Markup,
    Yaml,
    WeakKey,
}

pub(in crate::ruff) struct Match {
    code: Code,
    range: TextRange,
    message: String,
}

#[derive(Clone, Copy)]
pub(super) struct Target<'file, 'run> {
    pub(super) file: &'file FileContext<'run>,
    pub(super) site: Site<'file>,
    pub(super) call: Call<'file>,
}

pub(super) struct Matches(Vec<Match>);

impl Matches {
    pub(super) fn add(&mut self, code: Code, range: TextRange, message: impl Into<String>) {
        self.0.push(Match {
            code,
            range,
            message: message.into(),
        });
    }
}

pub(super) fn path_of(name: QualifiedName) -> Option<String> {
    (name.root == Root::Absolute).then_some(name.path)
}

pub(super) fn report(file: &FileContext<'_>, found: &mut Diagnostics, code: Code) {
    let matches = file.shared.config.get_or_init(|| matches_in(file));
    for matched in matches.iter().filter(|matched| matched.code == code) {
        found.push_range(&file.place, matched.range, matched.message.clone());
    }
}

fn matches_in(file: &FileContext<'_>) -> Vec<Match> {
    let mut matches = Matches(Vec::new());
    for site in sites::of_kind(file, NodeType::Call) {
        let Some(call) = call_arguments::call(site.ast, site.node) else {
            continue;
        };
        let target = Target { file, site, call };
        network::host_key(target, &mut matches);
        let Some(name) = own_names::callee(file, site).filter(|name| name.root == Root::Absolute)
        else {
            continue;
        };
        let Some((library, rest)) = name.path.split_once('.') else {
            continue;
        };
        match library {
            "requests" | "httpx" => network::certificate(target, library, rest, &mut matches),
            "ssl" | "OpenSSL" => network::ssl(target, &name.path, &mut matches),
            "pysnmp" => network::snmp(target, rest, &mut matches),
            "jinja2" | "mako" => templates::engine(target, &name.path, &mut matches),
            "markupsafe" | "flask" => templates::markup(target, &name.path, &mut matches),
            "yaml" => secrets::yaml_load(target, rest, &mut matches),
            "cryptography" | "Crypto" | "Cryptodome" => {
                secrets::weak_key(target, &name.path, &mut matches);
            }
            _ => {}
        }
    }
    matches.0
}
