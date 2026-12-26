use seedbed_python::{Expr, NodeId, NodeKind, Operator, TokenKind};
use seedbed_python_ast::{Ast, NodeType};
use seedbed_python_semantic::Root;

use crate::diagnostic::Diagnostics;
use crate::ruff::sites::{self, Site};
use crate::ruff::{call_arguments, constant_values};
use crate::rule::{Check, Origin, Rule};
use crate::run::FileContext;

pub(super) const BAD_FILE_PERMISSIONS: Rule = Rule {
    name: "bad-file-permissions",
    summary: "os.chmod with an overly permissive or invalid mask",
    advice: "grant only the owner what it needs, such as 0o600",
    origin: Origin::Ruff("S103"),
    exempt_roles: &[],
    check: Check::File(check),
};

fn check(file: &FileContext<'_>, found: &mut Diagnostics) {
    for site in sites::of_kind(file, NodeType::Call) {
        if !site.calls(file, "os.chmod") {
            continue;
        }
        let Some(mode) =
            call_arguments::call(site.ast, site.node).and_then(|call| call.argument("mode", 1))
        else {
            continue;
        };
        if let Some(message) = message_of(mask(file, site, mode)) {
            found.push_range(&file.place, site.range(mode), message);
        }
    }
}

fn message_of(bits: Bits) -> Option<String> {
    if bits.oversized || bits.ones & !VALID != 0 {
        return Some("`os.chmod` setting an invalid mask on file or directory".to_owned());
    }
    let is_permissive = bits.ones & DANGEROUS != 0;
    is_permissive.then(|| {
        format!(
            "`os.chmod` setting a permissive mask `{:#o}` on file or directory",
            bits.ones
        )
    })
}

const DANGEROUS: u64 = 0o12;
const VALID: u64 = 0o7777;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Bits {
    ones: u64,
    zeros: u64,
    oversized: bool,
}

impl Bits {
    fn exact(value: u64) -> Self {
        Self {
            ones: value,
            zeros: !value,
            oversized: false,
        }
    }

    fn combined(self, other: Self, op: Operator) -> Self {
        match op {
            Operator::BitOr => Self {
                ones: self.ones | other.ones,
                zeros: self.zeros & other.zeros,
                oversized: self.oversized || other.oversized,
            },
            Operator::BitAnd => Self {
                ones: self.ones & other.ones,
                zeros: self.zeros | other.zeros,
                oversized: self.oversized && other.oversized,
            },
            Operator::BitXor => Self {
                ones: (self.ones & other.zeros) | (self.zeros & other.ones),
                zeros: (self.ones & other.ones) | (self.zeros & other.zeros),
                oversized: self.oversized || other.oversized,
            },
            Operator::Add
            | Operator::Sub
            | Operator::Mult
            | Operator::MatMult
            | Operator::Div
            | Operator::Mod
            | Operator::Pow
            | Operator::LShift
            | Operator::RShift
            | Operator::FloorDiv => Self::default(),
        }
    }
}

enum Step {
    Read(NodeId),
    Join(Operator, NodeId, NodeId),
}

fn mask(file: &FileContext<'_>, site: Site<'_>, node: NodeId) -> Bits {
    let mut steps = vec![Step::Read(node)];
    let mut values = Vec::new();
    while let Some(step) = steps.pop() {
        match step {
            Step::Read(node) => {
                if let NodeKind::Expr(Expr::BinOp { left, op, right }) = site.ast.kind(node)
                    && is_bitwise(*op)
                {
                    steps.push(Step::Join(*op, *left, *right));
                    steps.push(Step::Read(*right));
                    steps.push(Step::Read(*left));
                } else {
                    values.push(leaf(file, site, node));
                }
            }
            Step::Join(op, left, right) => {
                let second: Bits = values.pop().unwrap_or_default();
                let first = values.pop().unwrap_or_default();
                let cancels = matches!(op, Operator::BitXor)
                    && first == second
                    && same_code(site.ast, left, right);
                values.push(if cancels {
                    Bits::exact(0)
                } else {
                    first.combined(second, op)
                });
            }
        }
    }
    values.pop().unwrap_or_default()
}

fn is_bitwise(op: Operator) -> bool {
    matches!(op, Operator::BitOr | Operator::BitAnd | Operator::BitXor)
}

fn leaf(file: &FileContext<'_>, site: Site<'_>, node: NodeId) -> Bits {
    if let Some(value) = constant_values::integer(site.ast, node) {
        let oversized = Bits {
            oversized: true,
            ..Bits::default()
        };
        return value.small().map_or(oversized, Bits::exact);
    }
    let NodeKind::Expr(Expr::Attribute { .. }) = site.ast.kind(node) else {
        return Bits::default();
    };
    site.name(file, node)
        .filter(|name| name.root == Root::Absolute)
        .and_then(|name| name.path.strip_prefix("stat.").and_then(stat_value))
        .map_or_else(Bits::default, Bits::exact)
}

fn same_code(ast: &Ast, left: NodeId, right: NodeId) -> bool {
    words(ast, left).eq(words(ast, right))
}

fn words(ast: &Ast, node: NodeId) -> impl Iterator<Item = &str> {
    let range = ast.range(node);
    let tokens = ast.tokens();
    let first = tokens.partition_point(|token| token.range.start < range.start);
    tokens
        .iter()
        .skip(first)
        .take_while(move |token| token.range.start < range.end)
        .filter(|token| {
            !matches!(
                token.kind,
                TokenKind::Comment | TokenKind::NonLogicalNewline
            )
        })
        .map(|token| ast.text(token.range))
}

fn stat_value(name: &str) -> Option<u64> {
    match name {
        "ST_MODE" | "S_IFDOOR" | "S_IFPORT" => Some(0o0),
        "ST_INO" | "S_IXOTH" | "UF_NODUMP" => Some(0o1),
        "ST_DEV" | "S_IWOTH" | "UF_IMMUTABLE" => Some(0o2),
        "ST_NLINK" => Some(0o3),
        "ST_UID" | "S_IROTH" | "UF_APPEND" => Some(0o4),
        "ST_GID" => Some(0o5),
        "ST_SIZE" => Some(0o6),
        "ST_ATIME" | "S_IRWXO" => Some(0o7),
        "ST_MTIME" | "S_IXGRP" | "UF_OPAQUE" => Some(0o10),
        "ST_CTIME" => Some(0o11),
        "S_IWGRP" | "UF_NOUNLINK" => Some(0o20),
        "S_IRGRP" | "UF_COMPRESSED" => Some(0o40),
        "S_IRWXG" => Some(0o70),
        "S_IEXEC" | "S_IXUSR" => Some(0o100),
        "S_IWRITE" | "S_IWUSR" => Some(0o200),
        "S_IREAD" | "S_IRUSR" => Some(0o400),
        "S_IRWXU" => Some(0o700),
        "S_ISVTX" => Some(0o1000),
        "S_ISGID" | "S_ENFMT" => Some(0o2000),
        "S_ISUID" => Some(0o4000),
        _ => None,
    }
}
