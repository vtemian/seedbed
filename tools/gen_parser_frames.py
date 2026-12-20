import argparse
from itertools import islice
from pathlib import Path

import port_runtime as runtime

ROOT = runtime.SOURCE.parent
CLAUSE = "ensures frame { specs.Preserves state.old state.new }"
GUARD = "panics_only_if { ¬ (specs.ValidMemo state.old) }"
GIVEN = "use Rattle.seedbed_python.crate.given as parser_frames"
CLAUSES = {"total_if", "panics_only_if", "ensures", "requires"}


def executable(module, text):
    source = runtime.erase(module, text).partition(runtime.TESTS)[0]
    return [word for word, _, _ in runtime.tokens(source)]


def loop_name(body):
    loops = [i for i, word in enumerate(body) if word in ("while", "loop", "for")]
    if not loops:
        return None
    if len(loops) != 1:
        raise ValueError("expected one parser loop")
    i = loops[0]
    if body[i:i + 2] == ["while", "index"]:
        return "index"
    if body[i] != "loop":
        raise ValueError("unrecognized parser loop")
    return "found" if body[i + 2:i + 4] == ["let", "found"] else "state"


def body_start(stream, words, brace):
    while words[brace - 1] in CLAUSES or words[brace - 2] == "ensures":
        end = runtime.after_brace(islice(stream, brace + 1, None))
        while stream[brace][1] < end:
            brace += 1
        brace = words.index("{", brace)
    return brace


def annotate(module, text):
    source, marker, tests = text.partition(runtime.TESTS)
    stream = list(runtime.tokens(source))
    words = [word for word, _, _ in stream]
    parts, loops = [], {}
    cursor = count = 0
    for i, (word, pos, _) in enumerate(stream):
        if word != "fn":
            continue
        j = words.index("{", i)
        if "Parser" not in words[i:j]:
            continue
        mutable = [k for k in range(i, j) if words[k:k + 3] == ["&", "mut", "Parser"]]
        if not mutable:
            continue
        if len(mutable) != 1 or words[mutable[0] - 2:mutable[0]] != ["state", ":"]:
            raise ValueError(f"unrecognized parser argument in {module}.{words[i + 1]}")
        count += 1
        j = body_start(stream, words, j)
        brace = stream[j][1]
        contract = source[pos:brace]
        if contract.count(CLAUSE) > 1:
            raise ValueError(f"duplicate token contract in {module}.{words[i + 1]}")
        missing = []
        if CLAUSE not in contract:
            missing.append(CLAUSE)
        if "total_if" in words[i:j] and "panics_only_if" not in words[i:j]:
            missing.append(GUARD)
        if missing:
            line = source.rfind("\n", 0, pos) + 1
            indent = source[line:pos].split("pub", 1)[0]
            if indent.strip():
                raise ValueError(f"unexpected function prefix in {module}.{words[i + 1]}")
            clauses = "".join(f"\n{indent}    {clause}" for clause in missing)
            parts.append(source[cursor:brace].rstrip() + clauses + "\n" + indent)
            cursor = brace
        end = runtime.after_brace(islice(stream, j + 1, None))
        loop = loop_name([w for w, _, _ in runtime.tokens(source[brace:end])])
        if loop:
            name = module.replace("/", "-") + "-" + words[i + 1]
            if name in loops:
                raise ValueError(f"duplicate parser loop in {name}")
            loops[name] = loop
    result = "".join(parts) + source[cursor:] + marker + tests
    if executable(module, text) != executable(module, result):
        raise ValueError(f"changed executable code in {module}")
    return result, count, loops


def invariant(name, loop):
    return f"""abbrev pub {name} {{𝓁}} : parser_frames.{name}-given {{𝓁, _}}
{name} = record {{
  loop-{loop} = λ now. Preserves now.args.state.old now.state.old;
}}
"""


def generate(root):
    src = root / "src"
    outputs = {}
    loops = {}
    count = 0
    for path in [src / "parser.rt", *sorted((src / "parser").glob("*.rt"))]:
        module = path.relative_to(src).with_suffix("").as_posix()
        outputs[path], functions, found = annotate(module, path.read_text())
        loops.update(found)
        count += functions
    proofs = root / "proofs/Invariants.antt"
    text = proofs.read_text()
    if GIVEN not in text:
        start = text.index("from Rattle.seedbed_python.crate.given use")
        text = text[:start] + GIVEN + "\n" + text[start:]
    for name, loop in sorted(loops.items()):
        if f"abbrev pub {name} " not in text:
            text += "\n" + invariant(name, loop)
    outputs[proofs] = text
    return outputs, count, loops


def main():
    parser = argparse.ArgumentParser(description="Generate parser preservation and memo safety contracts.")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    outputs, count, loops = generate(ROOT)
    for path, text in outputs.items():
        if text != path.read_text():
            if args.check:
                raise SystemExit(f"missing parser contract in {path}")
            path.write_text(text)
    print(f"{count} mutable parser functions, {len(loops)} loops")


if __name__ == "__main__":
    main()
