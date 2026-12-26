use seedbed_python::{Expr, LiteralKind, NodeId, NodeKind, TextRange};
use seedbed_python_ast::Ast;

use crate::ruff::assigned_call;
use crate::ruff::bandit_config::calls::{Code, Matches, Target};
use crate::ruff::{call_arguments, constant_values, seen_name};

pub(super) fn certificate(
    target: Target<'_, '_>,
    library: &str,
    function: &str,
    matches: &mut Matches,
) {
    let is_request = matches!(
        function,
        "get" | "options" | "head" | "post" | "put" | "patch" | "delete" | "request"
    ) || library == "httpx"
        && matches!(function, "stream" | "Client" | "AsyncClient");
    if !is_request {
        return;
    }
    let Some((keyword, value)) = target.call.keyword("verify") else {
        return;
    };
    let is_off = matches!(
        target.site.ast.kind(value),
        NodeKind::Expr(Expr::Constant { value, .. }) if matches!(value.kind, LiteralKind::False)
    );
    if is_off {
        let message = format!(
            "probable use of `{library}` call with `verify=False` disabling SSL certificate checks"
        );
        matches.add(Code::CertValidation, target.site.range(keyword), message);
    }
}

const INSECURE_PROTOCOLS: [&str; 9] = [
    "PROTOCOL_SSLv2",
    "PROTOCOL_SSLv3",
    "PROTOCOL_TLSv1",
    "PROTOCOL_TLSv1_1",
    "SSLv2_METHOD",
    "SSLv23_METHOD",
    "SSLv3_METHOD",
    "TLSv1_METHOD",
    "TLSv1_1_METHOD",
];

pub(super) fn written_name(ast: &Ast, node: NodeId) -> Option<TextRange> {
    if let NodeKind::Expr(Expr::Name { id, .. }) = ast.kind(node) {
        return Some(*id);
    }
    if let NodeKind::Expr(Expr::Attribute { attr, .. }) = ast.kind(node) {
        return Some(*attr);
    }
    None
}

pub(super) fn insecure_protocol(ast: &Ast, node: NodeId) -> Option<String> {
    let name = ast.identifier(written_name(ast, node)?);
    INSECURE_PROTOCOLS
        .contains(&&*name)
        .then(|| name.into_owned())
}

pub(super) fn ssl(target: Target<'_, '_>, path: &str, matches: &mut Matches) {
    let keyword = match path {
        "ssl.wrap_socket" => "ssl_version",
        "OpenSSL.SSL.Context" => "method",
        _ => return,
    };
    let Some((node, value)) = target.call.keyword(keyword) else {
        if path == "ssl.wrap_socket" {
            let range = target.site.range(target.site.node);
            let message = "`ssl.wrap_socket` called without an `ssl_version`";
            matches.add(Code::SslNoVersion, range, message);
        }
        return;
    };
    if let Some(protocol) = insecure_protocol(target.site.ast, value) {
        let message = format!("call made with insecure SSL protocol: `{protocol}`");
        matches.add(Code::SslVersion, target.site.range(node), message);
    }
}

pub(super) fn snmp(target: Target<'_, '_>, rest: &str, matches: &mut Matches) {
    let Some(inner) = rest.strip_prefix("hlapi.") else {
        return;
    };
    match inner.rsplit('.').next() {
        Some("CommunityData") => version(target, matches),
        Some("UsmUserData") if target.call.args.len() + target.call.keywords.len() < 3 => {
            let message = "SNMPv3 without encryption is insecure; use an authentication key and a \
                           privacy key";
            let range = target.site.range(target.call.func);
            matches.add(Code::SnmpCryptography, range, message);
        }
        Some(_) | None => {}
    }
}

fn version(target: Target<'_, '_>, matches: &mut Matches) {
    let Some((keyword, value)) = target.call.keyword("mpModel") else {
        return;
    };
    let model = constant_values::integer(target.site.ast, value).and_then(|value| value.small());
    if matches!(model, Some(0 | 1)) {
        let message = "the use of SNMPv1 and SNMPv2 is insecure; use SNMPv3";
        matches.add(Code::SnmpVersion, target.site.range(keyword), message);
    }
}

pub(super) fn host_key(target: Target<'_, '_>, matches: &mut Matches) {
    let Target { file, site, call } = target;
    let NodeKind::Expr(Expr::Attribute { value, attr, .. }) = site.ast.kind(call.func) else {
        return;
    };
    if site.ast.identifier(*attr) != "set_missing_host_key_policy" {
        return;
    }
    let Some(policy) = call.argument("policy", 0) else {
        return;
    };
    let class = call_arguments::call(site.ast, policy).map_or(policy, |call| call.func);
    let is_trusting = seen_name::qualified_name(file, site.place(class))
        .map(|name| name.path)
        .is_some_and(|path| {
            matches!(
                path.as_str(),
                "paramiko.client.AutoAddPolicy"
                    | "paramiko.client.WarningPolicy"
                    | "paramiko.AutoAddPolicy"
                    | "paramiko.WarningPolicy"
            )
        });
    let is_client = || {
        assigned_call::name_of(file, site, *value).is_some_and(|name| {
            name.is("paramiko.client.SSHClient") || name.is("paramiko.SSHClient")
        })
    };
    if is_trusting && is_client() {
        let message = "paramiko call with a policy that trusts an unknown host key";
        matches.add(Code::HostKey, site.range(policy), message);
    }
}
