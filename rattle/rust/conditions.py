"""Check the condition model on projections of real Rattle trees against rustc."""

import argparse
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from grammar import Case, syntax
from oracle import compiler, read_rows, require, validate_tree

ROOT = Path(__file__).resolve().parent
KINDS = {
    int(code): name
    for module in ("kind.rt", "syntax.rt")
    for name, code in re.findall(r"pub const (\w+): usize = (\d+);", (ROOT / "src" / module).read_text())
}
OWNERS = {
    "IfExpression.1": ("IF", "IF_KW"),
    "PredicateLoopExpression.1": ("WHILE", "WHILE_KW"),
    "MatchArmGuard.1": ("MATCH_ARM", "IF_KW"),
    "LetStatement.1": ("LET_STMT", "EQ"),
}


def project(tree, rule):
    kinds = [KINDS[row[0]] for row in tree]

    def children(parent):
        first = tree[parent][3]
        end = parent
        result = []
        while end > first:
            result.append(end - 1)
            end = tree[end - 1][3]
        require(end == first, ("crossing subtrees", parent))
        return result[::-1]

    def expr(i):
        nodes = children(i)
        first = 0
        while first < len(nodes) and kinds[nodes[first]] == "ATTRIBUTE":
            first += 1
        nodes = nodes[first:]
        shape = [kinds[i], *(kinds[j] for j in nodes)]
        match shape:
            case ["VALUE_PATH", "IDENT"]:
                return "value"
            case ["LET_EXPR", "LET_KW", "PATTERN", "EQ", _]:
                return f"(unary binding {expr(nodes[3])})"
            case ["BINARY", _, "AND" | "OR", _]:
                op = "conjunction" if shape[2] == "AND" else "other"
                return f"(binary {op} {expr(nodes[0])} {expr(nodes[2])})"
            case ["PAREN", "LPAREN", _, "RPAREN"]:
                return f"(unary grouped {expr(nodes[1])})"
            case ["CALL", "VALUE_PATH", "LPAREN", _, "RPAREN"]:
                return f"(binary other {expr(nodes[0])} {expr(nodes[2])})"
            case ["IF", "IF_KW", _, "BLOCK", "ELSE_KW", "BLOCK"]:
                for block in (nodes[2], nodes[4]):
                    require([kinds[n] for n in children(block)] == ["LBRACE", "VALUE_PATH", "RBRACE"], block)
                return f"(unary condition {expr(nodes[1])})"
        raise ValueError(("unmodeled condition", shape))

    owner, marker = OWNERS[rule]
    for i in reversed(range(len(tree))):
        if kinds[i] == owner:
            nodes = children(i)
            for left, right in zip(nodes, nodes[1:]):
                if kinds[left] == marker:
                    return expr(right)
    raise ValueError(("missing condition", owner, marker))


def witnesses(driver, path):
    yield "pub mod Conditions"
    yield "from specs.Conditions use value, unary, binary, binding, grouped, condition, conjunction, other"
    yield "from specs.Conditions use result, run, emit, postorder"
    yield "from std.Bool use true, false"
    yield "from std.List use []"
    yield "from std.Path use ◌≡◌"
    cases = [case for case in syntax() if case.rule in OWNERS]
    cases += [
        Case("IfExpression.1", "fn f(){ if p || (if let x=y {a} else {b}) {} }", True),
        Case("IfExpression.1", "fn f(){ if p || (if let x=y || z {a} else {b}) {} }", False),
        Case("IfExpression.1", "fn f(){ if a && let y=(let x=q) {} }", False),
    ]
    for i, case in enumerate(cases):
        ok = compiler(case.source, "-Zparse-crate-root-only") is not None
        require(ok == case.rustc_accepts, ("unexpected rustc decision", case))
        size = path.write_bytes(case.source.encode())
        tree, error = read_rows(driver, path, 4, "--raw")
        require(error is None, ("missing raw tree", case, error))
        validate_tree(tree, size)
        checked, issue = read_rows(driver, path, 4)
        if ok:
            require(issue is None and checked == tree, ("changed checked tree", case, issue))
        else:
            require(issue is not None and issue[0] == 13, ("expected let rejection", case, issue))
        term = project(tree, case.rule)
        allow = "false" if case.rule == "LetStatement.1" else "true"
        print(f"case{i} {case.source}", flush=True)
        yield f"pub case{i} : result {allow} (run (emit {term} []) []) ≡ {str(ok).lower()}"
        yield f"case{i} = postorder {term} {allow}"


def check_witnesses(std, module, theorem, generate, *drivers):
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        project = {"name": "specs", "mounts": {"std": str(std.resolve())}}
        (root / "antt-project.json").write_text(json.dumps(project))
        (root / "src").mkdir()
        shutil.copyfile(ROOT / f"specs/{module}.antt", root / f"src/{module}.antt")
        lines = generate(*drivers, root / "case.rs")
        (root / "src/Lib.antt").write_text("\n".join(lines) + "\n", encoding="utf-8")
        env = dict(os.environ, ANTT_CACHE_DIR=str(root / "cache"))
        subprocess.run(["antt", "check", "-j", "1", "src"], cwd=root, env=env, check=True)
        subprocess.run(["antt-core", "--kernel", "both", "-j", "1", "--show",
                        f"specs.{module}.{theorem}", "cache"], cwd=root, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree")
    parser.add_argument("std", type=Path, help="path to the pinned antt/lib")
    args = parser.parse_args()
    check_witnesses(args.std, "Conditions", "postorder", witnesses, args.tree)


if __name__ == "__main__":
    main()
