use std::borrow::Cow;

use seedbed_python::{NodeId, NodeKind, Stmt};
use seedbed_python_ast::NodeType;

use super::casing::{
    is_acronym, is_camelcase, is_cased_lowercase, is_cased_uppercase, is_ignored, is_lowercase,
};
use crate::diagnostic::Diagnostics;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

const CONVENTIONS: [(&str, &str); 17] = [
    ("altair", "alt"),
    ("datetime", "dt"),
    ("matplotlib", "mpl"),
    ("matplotlib.pyplot", "plt"),
    ("networkx", "nx"),
    ("numpy", "np"),
    ("numpy.typing", "npt"),
    ("pandas", "pd"),
    ("seaborn", "sns"),
    ("tensorflow", "tf"),
    ("tkinter", "tk"),
    ("holoviews", "hv"),
    ("panel", "pn"),
    ("plotly.express", "px"),
    ("polars", "pl"),
    ("pyarrow", "pa"),
    ("xml.etree.ElementTree", "ET"),
];

pub(super) const CONSTANT_IMPORTED_AS_NON_CONSTANT: Rule = Rule {
    name: "constant-imported-as-non-constant",
    summary: "a constant imported under a name that is not a constant",
    advice: "keep the upper case name",
    origin: Origin::Ruff("N811"),
    exempt_roles: &[],
    check: Check::File(constant_as_non_constant),
};

pub(super) const LOWERCASE_IMPORTED_AS_NON_LOWERCASE: Rule = Rule {
    name: "lowercase-imported-as-non-lowercase",
    summary: "a lower case name imported under a name that is not lower case",
    advice: "keep the lower case name",
    origin: Origin::Ruff("N812"),
    exempt_roles: &[],
    check: Check::File(lowercase_as_non_lowercase),
};

pub(super) const CAMELCASE_IMPORTED_AS_LOWERCASE: Rule = Rule {
    name: "camelcase-imported-as-lowercase",
    summary: "a CamelCase name imported as a lower case one",
    advice: "keep the CamelCase name",
    origin: Origin::Ruff("N813"),
    exempt_roles: &[],
    check: Check::File(camelcase_as_lowercase),
};

pub(super) const CAMELCASE_IMPORTED_AS_CONSTANT: Rule = Rule {
    name: "camelcase-imported-as-constant",
    summary: "a CamelCase name imported as a constant",
    advice: "keep the CamelCase name",
    origin: Origin::Ruff("N814"),
    exempt_roles: &[],
    check: Check::File(camelcase_as_constant),
};

pub(super) const CAMELCASE_IMPORTED_AS_ACRONYM: Rule = Rule {
    name: "camelcase-imported-as-acronym",
    summary: "a CamelCase name imported as its acronym",
    advice: "keep the full name",
    origin: Origin::Ruff("N817"),
    exempt_roles: &[],
    check: Check::File(camelcase_as_acronym),
};

struct Renamed<'file> {
    statement: NodeId,
    alias: NodeId,
    name: Cow<'file, str>,
    short: Cow<'file, str>,
}

impl Renamed<'_> {
    fn is_ignored(&self) -> bool {
        is_ignored(&self.name) || is_ignored(&self.short)
    }

    fn report(&self, file: &FileContext<'_>, found: &mut Diagnostics, what: &str) {
        let (name, short) = (&self.name, &self.short);
        found.push(file, self.alias, format!("{what}: `{name}` as `{short}`"));
    }
}

fn renamed<'file>(file: &FileContext<'file>) -> impl Iterator<Item = Renamed<'file>> {
    let ast = file.ast;
    ast.of_kinds(&[NodeType::Import, NodeType::ImportFrom])
        .flat_map(move |statement| {
            ast.children(statement).filter_map(move |node| {
                let NodeKind::Alias(alias) = ast.kind(node) else {
                    return None;
                };
                let short = ast.identifier(alias.asname?);
                let name = last_segment(ast.identifier(alias.name));
                Some(Renamed {
                    statement,
                    alias: node,
                    name,
                    short,
                })
            })
        })
}

fn last_segment(path: Cow<'_, str>) -> Cow<'_, str> {
    match path {
        Cow::Borrowed(path) => Cow::Borrowed(path.rsplit('.').next().unwrap_or(path).trim()),
        Cow::Owned(path) => Cow::Owned(path.rsplit('.').next().unwrap_or(&path).trim().to_owned()),
    }
}

fn constant_as_non_constant(file: &FileContext<'_>, found: &mut Diagnostics) {
    for import in renamed(file) {
        let (name, short) = (&import.name, &import.short);
        let is_single_letter = name.chars().nth(1).is_none() && is_camelcase(short);
        if is_cased_uppercase(name)
            && !is_cased_uppercase(short)
            && !is_single_letter
            && !import.is_ignored()
        {
            import.report(file, found, "constant imported as non-constant");
        }
    }
}

fn lowercase_as_non_lowercase(file: &FileContext<'_>, found: &mut Diagnostics) {
    for import in renamed(file) {
        if is_cased_lowercase(&import.name) && !is_lowercase(&import.short) && !import.is_ignored()
        {
            import.report(file, found, "lowercase imported as non-lowercase");
        }
    }
}

fn camelcase_as_lowercase(file: &FileContext<'_>, found: &mut Diagnostics) {
    for import in renamed(file) {
        if is_camelcase(&import.name) && is_cased_lowercase(&import.short) && !import.is_ignored() {
            import.report(file, found, "CamelCase imported as lowercase");
        }
    }
}

fn camelcase_as_constant(file: &FileContext<'_>, found: &mut Diagnostics) {
    for import in renamed(file) {
        let (name, short) = (&import.name, &import.short);
        if short.chars().nth(1).is_some()
            && is_camelcase(name)
            && is_cased_uppercase(short)
            && !is_acronym(name, short)
            && !import.is_ignored()
        {
            import.report(file, found, "CamelCase imported as constant");
        }
    }
}

fn camelcase_as_acronym(file: &FileContext<'_>, found: &mut Diagnostics) {
    for import in renamed(file) {
        let (name, short) = (&import.name, &import.short);
        if is_camelcase(name)
            && is_cased_uppercase(short)
            && is_acronym(name, short)
            && !import.is_ignored()
            && !is_conventional(file, &import)
        {
            import.report(file, found, "CamelCase imported as acronym");
        }
    }
}

fn is_conventional(file: &FileContext<'_>, import: &Renamed<'_>) -> bool {
    let ast = file.ast;
    let NodeKind::Alias(alias) = ast.kind(import.alias) else {
        return false;
    };
    let written = ast.identifier(alias.name);
    let full = if let NodeKind::Stmt(Stmt::ImportFrom { module, level, .. }) =
        ast.kind(import.statement)
    {
        let Some(module) = module.filter(|_| level.unwrap_or_default() == 0) else {
            return false;
        };
        Cow::Owned(format!("{}.{written}", ast.identifier(module)))
    } else {
        written
    };
    CONVENTIONS
        .iter()
        .any(|(path, short)| full == *path && import.short == *short)
}
