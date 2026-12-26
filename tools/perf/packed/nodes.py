"""Generate lossless node codecs from the Rattle tree schema."""

import re

from packed.access import HERE, edit

# Conservative payload widths including four-byte slots for the small enums.
WIDTHS = {
    "u32": 4, "NodeId": 4, "Option<NodeId>": 8, "NodeList": 8,
    "OptionalNodeList": 8, "IdentifierList": 8, "CmpOperatorList": 8,
    "Operator": 4, "UnaryOperator": 4, "BoolOperator": 4, "ExprContext": 4,
}


def storage(source):
    declarations = []
    pack = []
    unpack = []

    def case(declaration, pattern, short, original=None, restored=None):
        declarations.append(f"    {declaration},")
        pack.append(f"        {pattern} => ShortKind::{short},")
        unpack.append(f"            ShortKind::{restored or short} => {original or pattern},")

    # Keep one shared span if the two ranges coincide. Fall through to a
    # lossless wide node for arbitrary caller-constructed inputs.
    case("Name(ExprContext)",
         "NodeKind::Expr(Expr::Name { id, ctx }) if id.start == node.range.start && id.end == node.range.end",
         "Name(ctx)", "NodeKind::Expr(Expr::Name { id: range, ctx })")
    case("Constant(LiteralKind)",
         "NodeKind::Expr(Expr::Constant { value, kind: None }) if value.range.start == node.range.start && value.range.end == node.range.end",
         "Constant(value.kind)",
         "NodeKind::Expr(Expr::Constant { value: Literal { range, kind }, kind: None })",
         "Constant(kind)")
    case("Attribute(NodeId, ShortRange, ExprContext)",
         "NodeKind::Expr(Expr::Attribute { value, attr, ctx }) if fits(attr)",
         "Attribute(value, short_range(attr), ctx)",
         "NodeKind::Expr(Expr::Attribute { value, attr: long_range(attr), ctx })",
         "Attribute(value, attr, ctx)")
    case("Keyword(ShortRange, NodeId)",
         "NodeKind::Keyword(Keyword { arg: Some(arg), value }) if fits(arg)",
         "Keyword(short_range(arg), value)",
         "NodeKind::Keyword(Keyword { arg: Some(long_range(arg)), value })",
         "Keyword(arg, value)")
    case("Unpack(NodeId)", "NodeKind::Keyword(Keyword { arg: None, value })", "Unpack(value)")
    case("Arg(ShortRange, Option<NodeId>)",
         "NodeKind::Arg(Arg { arg, annotation, type_comment: None }) if fits(arg)",
         "Arg(short_range(arg), annotation)",
         "NodeKind::Arg(Arg { arg: long_range(arg), annotation, type_comment: None })",
         "Arg(arg, annotation)")
    for kind in ("Comprehension", "WithItem", "MatchCase"):
        case(f"{kind}({kind})", f"NodeKind::{kind}(item)", f"{kind}(item)")

    # Project both directions from the same field list. Missing metadata
    # is represented by a literal None in both patterns, never discarded.
    for group in ("Expr", "Stmt", "Mod"):
        block = source.split(f"pub enum {group} {{\n", 1)[1].split("\n}", 1)[0]
        for variant, fields in re.findall(r"^    (\w+)(?: \{([^{}]*)\})?,", block, re.M):
            name = group + variant
            keys, types, args = [], [], []
            for entry in fields.strip().split(","):
                if not entry.strip():
                    continue
                field, ty = entry.strip().split(": ")
                if field == "type_comment":
                    if ty != "Option<Literal>":
                        raise ValueError(f"unexpected type comment on {name}")
                    args.append("type_comment: None")
                else:
                    keys.append(field)
                    types.append(ty)
                    args.append(field)
            if sum(WIDTHS.get(ty, 100) for ty in types) > 20:
                continue
            payload = " { " + ", ".join(args) + " }" if args else ""
            signature = "(" + ", ".join(types) + ")" if types else ""
            values = "(" + ", ".join(keys) + ")" if keys else ""
            case(name + signature, f"NodeKind::{group}({group}::{variant}{payload})", name + values)

    for variant in ("ExprCall", "ExprBinOp", "ExprCompare", "ExprTuple", "ExprList",
                    "ExprSubscript", "StmtAssign", "StmtIf", "ModModule"):
        if not any(item.startswith("    " + variant + "(") for item in declarations):
            raise ValueError(f"missing inline case {variant}")
    return (HERE / "nodes.rt").read_text().replace("@DECLARATIONS@", "\n".join(declarations)).replace(
        "@PACK@", "\n".join(pack)).replace("@UNPACK@", "\n".join(unpack))


def pack_nodes(package):
    src = package / "src"
    tree = src / "tree.rt"
    storage_code = storage(tree.read_text())
    edit(tree, ("    pub nodes: Vec<Node>,", "    pub nodes: Nodes,"),
         ("        self.nodes.push(node);", "        self.nodes.push(node)?;"),
         ("impl Tree {", storage_code + "\n" + (HERE / "node_tests.rt").read_text() + "\nimpl Tree {"))
    edit(src / "parser.rt",
         ("nodes: Vec::with_capacity(", "nodes: crate::tree::Nodes::with_capacity(", 2),
         ("(owned_node_capacity(count)),\n        lists: Vec::new(),",
          "(owned_node_capacity(count)),\n        lists: Vec::with_capacity(count / 2),"))
    edit(src / "check.rt", ("nodes: Vec::new(),", "nodes: crate::tree::Nodes::with_capacity(0),"))
