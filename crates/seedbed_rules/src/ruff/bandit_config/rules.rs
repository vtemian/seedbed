use crate::diagnostic::Diagnostics;
use crate::ruff::bandit_config::calls::{Code, report};
use crate::ruff::bandit_config::defaults;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(crate) const RULES: &[&Rule] = &[
    &JINJA2_AUTOESCAPE_FALSE,
    &MAKO_TEMPLATES,
    &REQUEST_WITH_NO_CERT_VALIDATION,
    &SNMP_INSECURE_VERSION,
    &SNMP_WEAK_CRYPTOGRAPHY,
    &SSH_NO_HOST_KEY_VERIFICATION,
    &SSL_INSECURE_VERSION,
    &SSL_WITH_BAD_DEFAULTS,
    &SSL_WITH_NO_VERSION,
    &UNSAFE_MARKUP_USE,
    &UNSAFE_YAML_LOAD,
    &WEAK_CRYPTOGRAPHIC_KEY,
];

pub(super) const JINJA2_AUTOESCAPE_FALSE: Rule = Rule {
    name: "jinja2-autoescape-false",
    summary: "a jinja2 environment with autoescape turned off",
    advice: "set autoescape=True or use select_autoescape",
    origin: Origin::Ruff("S701"),
    exempt_roles: &[],
    check: Check::File(jinja2_autoescape_false),
};

pub(super) const MAKO_TEMPLATES: Rule = Rule {
    name: "mako-templates",
    summary: "a mako template, which does not escape by default",
    advice: "make sure every value shown in the page is escaped",
    origin: Origin::Ruff("S702"),
    exempt_roles: &[],
    check: Check::File(mako_templates),
};

pub(super) const REQUEST_WITH_NO_CERT_VALIDATION: Rule = Rule {
    name: "request-with-no-cert-validation",
    summary: "a request with verify=False, which skips the certificate check",
    advice: "keep certificate checking on",
    origin: Origin::Ruff("S501"),
    exempt_roles: &[],
    check: Check::File(request_with_no_cert_validation),
};

pub(super) const SNMP_INSECURE_VERSION: Rule = Rule {
    name: "snmp-insecure-version",
    summary: "SNMPv1 or SNMPv2c, which are not encrypted",
    advice: "use SNMPv3",
    origin: Origin::Ruff("S508"),
    exempt_roles: &[],
    check: Check::File(snmp_insecure_version),
};

pub(super) const SNMP_WEAK_CRYPTOGRAPHY: Rule = Rule {
    name: "snmp-weak-cryptography",
    summary: "SNMPv3 without encryption",
    advice: "pass an authentication key and a privacy key",
    origin: Origin::Ruff("S509"),
    exempt_roles: &[],
    check: Check::File(snmp_weak_cryptography),
};

pub(super) const SSH_NO_HOST_KEY_VERIFICATION: Rule = Rule {
    name: "ssh-no-host-key-verification",
    summary: "a paramiko call that trusts unknown host keys",
    advice: "keep the default host key policy, which rejects",
    origin: Origin::Ruff("S507"),
    exempt_roles: &[],
    check: Check::File(ssh_no_host_key_verification),
};

pub(super) const SSL_INSECURE_VERSION: Rule = Rule {
    name: "ssl-insecure-version",
    summary: "an insecure SSL or TLS protocol version",
    advice: "use TLS 1.2 or later",
    origin: Origin::Ruff("S502"),
    exempt_roles: &[],
    check: Check::File(ssl_insecure_version),
};

pub(super) const SSL_WITH_BAD_DEFAULTS: Rule = Rule {
    name: "ssl-with-bad-defaults",
    summary: "an insecure SSL protocol as a parameter default",
    advice: "default to TLS 1.2 or later",
    origin: Origin::Ruff("S503"),
    exempt_roles: &[],
    check: Check::File(defaults::check),
};

pub(super) const SSL_WITH_NO_VERSION: Rule = Rule {
    name: "ssl-with-no-version",
    summary: "ssl.wrap_socket with no protocol version",
    advice: "pass ssl_version",
    origin: Origin::Ruff("S504"),
    exempt_roles: &[],
    check: Check::File(ssl_with_no_version),
};

pub(super) const UNSAFE_MARKUP_USE: Rule = Rule {
    name: "unsafe-markup-use",
    summary: "Markup on a value that is not a literal",
    advice: "use markupsafe.escape",
    origin: Origin::Ruff("S704"),
    exempt_roles: &[],
    check: Check::File(unsafe_markup_use),
};

pub(super) const UNSAFE_YAML_LOAD: Rule = Rule {
    name: "unsafe-yaml-load",
    summary: "yaml.load with an unsafe loader",
    advice: "use yaml.safe_load",
    origin: Origin::Ruff("S506"),
    exempt_roles: &[],
    check: Check::File(unsafe_yaml_load),
};

pub(super) const WEAK_CRYPTOGRAPHIC_KEY: Rule = Rule {
    name: "weak-cryptographic-key",
    summary: "a cryptographic key that is too short",
    advice: "use 2048 bits for RSA and DSA and 224 for EC",
    origin: Origin::Ruff("S505"),
    exempt_roles: &[],
    check: Check::File(weak_cryptographic_key),
};

fn jinja2_autoescape_false(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Code::Autoescape);
}

fn mako_templates(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Code::Mako);
}

fn request_with_no_cert_validation(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Code::CertValidation);
}

fn snmp_insecure_version(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Code::SnmpVersion);
}

fn snmp_weak_cryptography(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Code::SnmpCryptography);
}

fn ssh_no_host_key_verification(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Code::HostKey);
}

fn ssl_insecure_version(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Code::SslVersion);
}

fn ssl_with_no_version(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Code::SslNoVersion);
}

fn unsafe_markup_use(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Code::Markup);
}

fn unsafe_yaml_load(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Code::Yaml);
}

fn weak_cryptographic_key(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Code::WeakKey);
}
