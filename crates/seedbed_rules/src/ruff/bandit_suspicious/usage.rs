use crate::diagnostic::Diagnostics;
use crate::ruff::bandit_suspicious::report::report;
use crate::ruff::bandit_suspicious::usage_of::Usage;
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const PICKLE: Rule = Rule {
    name: "suspicious-pickle-usage",
    summary: "unpickling data that may be untrusted",
    advice: "use a format that cannot run code, such as JSON",
    origin: Origin::Ruff("S301"),
    exempt_roles: &[],
    check: Check::File(pickle),
};

pub(super) const MARSHAL: Rule = Rule {
    name: "suspicious-marshal-usage",
    summary: "deserialization with the marshal module",
    advice: "use a format that cannot run code, such as JSON",
    origin: Origin::Ruff("S302"),
    exempt_roles: &[],
    check: Check::File(marshal),
};

pub(super) const INSECURE_HASH: Rule = Rule {
    name: "suspicious-insecure-hash-usage",
    summary: "an MD2, MD4, MD5 or SHA1 hash function",
    advice: "use SHA-256 or stronger",
    origin: Origin::Ruff("S303"),
    exempt_roles: &[],
    check: Check::File(insecure_hash),
};

pub(super) const INSECURE_CIPHER: Rule = Rule {
    name: "suspicious-insecure-cipher-usage",
    summary: "an insecure cipher",
    advice: "use AES",
    origin: Origin::Ruff("S304"),
    exempt_roles: &[],
    check: Check::File(insecure_cipher),
};

pub(super) const INSECURE_CIPHER_MODE: Rule = Rule {
    name: "suspicious-insecure-cipher-mode-usage",
    summary: "an insecure block cipher mode",
    advice: "use CBC, CTR or an authenticated mode",
    origin: Origin::Ruff("S305"),
    exempt_roles: &[],
    check: Check::File(insecure_cipher_mode),
};

pub(super) const MKTEMP: Rule = Rule {
    name: "suspicious-mktemp-usage",
    summary: "the insecure and deprecated mktemp",
    advice: "use mkstemp or NamedTemporaryFile",
    origin: Origin::Ruff("S306"),
    exempt_roles: &[],
    check: Check::File(mktemp),
};

pub(super) const EVAL: Rule = Rule {
    name: "suspicious-eval-usage",
    summary: "a call to eval, which can run any code",
    advice: "use ast.literal_eval",
    origin: Origin::Ruff("S307"),
    exempt_roles: &[],
    check: Check::File(eval),
};

pub(super) const MARK_SAFE: Rule = Rule {
    name: "suspicious-mark-safe-usage",
    summary: "mark_safe, which can expose cross-site scripting",
    advice: "use format_html",
    origin: Origin::Ruff("S308"),
    exempt_roles: &[],
    check: Check::File(mark_safe),
};

pub(super) const URL_OPEN: Rule = Rule {
    name: "suspicious-url-open-usage",
    summary: "a URL opened without checking its scheme",
    advice: "permit only the schemes you expect",
    origin: Origin::Ruff("S310"),
    exempt_roles: &[],
    check: Check::File(url_open),
};

pub(super) const RANDOM: Rule = Rule {
    name: "suspicious-non-cryptographic-random-usage",
    summary: "a pseudo-random generator that is not suitable for security",
    advice: "use the secrets module",
    origin: Origin::Ruff("S311"),
    exempt_roles: &[],
    check: Check::File(random),
};

pub(super) const TELNET: Rule = Rule {
    name: "suspicious-telnet-usage",
    summary: "Telnet, which is not encrypted",
    advice: "use SSH",
    origin: Origin::Ruff("S312"),
    exempt_roles: &[],
    check: Check::File(telnet),
};

pub(super) const XML_C_ELEMENT_TREE: Rule = Rule {
    name: "suspicious-xmlc-element-tree-usage",
    summary: "XML parsed with cElementTree, open to XML attacks",
    advice: "use defusedxml",
    origin: Origin::Ruff("S313"),
    exempt_roles: &[],
    check: Check::File(xml_c_element_tree),
};

pub(super) const XML_ELEMENT_TREE: Rule = Rule {
    name: "suspicious-xml-element-tree-usage",
    summary: "XML parsed with ElementTree, open to XML attacks",
    advice: "use defusedxml",
    origin: Origin::Ruff("S314"),
    exempt_roles: &[],
    check: Check::File(xml_element_tree),
};

pub(super) const XML_EXPAT_READER: Rule = Rule {
    name: "suspicious-xml-expat-reader-usage",
    summary: "XML parsed with expatreader, open to XML attacks",
    advice: "use defusedxml",
    origin: Origin::Ruff("S315"),
    exempt_roles: &[],
    check: Check::File(xml_expat_reader),
};

pub(super) const XML_EXPAT_BUILDER: Rule = Rule {
    name: "suspicious-xml-expat-builder-usage",
    summary: "XML parsed with expatbuilder, open to XML attacks",
    advice: "use defusedxml",
    origin: Origin::Ruff("S316"),
    exempt_roles: &[],
    check: Check::File(xml_expat_builder),
};

pub(super) const XML_SAX: Rule = Rule {
    name: "suspicious-xml-sax-usage",
    summary: "XML parsed with sax, open to XML attacks",
    advice: "use defusedxml",
    origin: Origin::Ruff("S317"),
    exempt_roles: &[],
    check: Check::File(xml_sax),
};

pub(super) const XML_MINI_DOM: Rule = Rule {
    name: "suspicious-xml-mini-dom-usage",
    summary: "XML parsed with minidom, open to XML attacks",
    advice: "use defusedxml",
    origin: Origin::Ruff("S318"),
    exempt_roles: &[],
    check: Check::File(xml_mini_dom),
};

pub(super) const XML_PULL_DOM: Rule = Rule {
    name: "suspicious-xml-pull-dom-usage",
    summary: "XML parsed with pulldom, open to XML attacks",
    advice: "use defusedxml",
    origin: Origin::Ruff("S319"),
    exempt_roles: &[],
    check: Check::File(xml_pull_dom),
};

pub(super) const FTP: Rule = Rule {
    name: "suspicious-ftp-lib-usage",
    summary: "FTP, which is not encrypted",
    advice: "use SFTP or SCP",
    origin: Origin::Ruff("S321"),
    exempt_roles: &[],
    check: Check::File(ftp),
};

pub(super) const UNVERIFIED_CONTEXT: Rule = Rule {
    name: "suspicious-unverified-context-usage",
    summary: "an SSL context that does not verify certificates",
    advice: "use ssl.create_default_context",
    origin: Origin::Ruff("S323"),
    exempt_roles: &[],
    check: Check::File(unverified_context),
};

fn pickle(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::Pickle, PICKLE.summary);
}

fn marshal(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::Marshal, MARSHAL.summary);
}

fn insecure_hash(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::InsecureHash, INSECURE_HASH.summary);
}

fn insecure_cipher(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::InsecureCipher, INSECURE_CIPHER.summary);
}

fn insecure_cipher_mode(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(
        file,
        found,
        Usage::InsecureCipherMode,
        INSECURE_CIPHER_MODE.summary,
    );
}

fn mktemp(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::Mktemp, MKTEMP.summary);
}

fn eval(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::Eval, EVAL.summary);
}

fn mark_safe(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::MarkSafe, MARK_SAFE.summary);
}

fn url_open(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::UrlOpen, URL_OPEN.summary);
}

fn random(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::Random, RANDOM.summary);
}

fn telnet(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::Telnet, TELNET.summary);
}

fn xml_c_element_tree(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::CElementTree, XML_C_ELEMENT_TREE.summary);
}

fn xml_element_tree(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::ElementTree, XML_ELEMENT_TREE.summary);
}

fn xml_expat_reader(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::ExpatReader, XML_EXPAT_READER.summary);
}

fn xml_expat_builder(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::ExpatBuilder, XML_EXPAT_BUILDER.summary);
}

fn xml_sax(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::Sax, XML_SAX.summary);
}

fn xml_mini_dom(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::MiniDom, XML_MINI_DOM.summary);
}

fn xml_pull_dom(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::PullDom, XML_PULL_DOM.summary);
}

fn ftp(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(file, found, Usage::Ftp, FTP.summary);
}

fn unverified_context(file: &FileContext<'_>, found: &mut Diagnostics) {
    report(
        file,
        found,
        Usage::UnverifiedContext,
        UNVERIFIED_CONTEXT.summary,
    );
}
