import argparse
from collections import defaultdict
from graphlib import TopologicalSorter

from gen_parser_frames import ROOT, executable


def definitions(module, text):
    words = executable(module, text)
    for i, word in enumerate(words):
        if word != "fn":
            continue
        start = words.index("{", i)
        params = [words[j - 1] for j in range(i, start) if words[j] == ":"]
        if "budget" not in params:
            continue
        level = 1
        end = start
        while level:
            end += 1
            level += (words[end] == "{") - (words[end] == "}")
        name = module.replace("/", "-") + "-" + words[i + 1]
        yield name, params, words[start + 1:end]


def dependencies(bodies):
    names = defaultdict(set)
    for name in bodies:
        names[name.rsplit("-", 1)[1]].add(name)
    edges = {}
    for name, body in bodies.items():
        callees = set()
        module = name.rsplit("-", 1)[0]
        for i, word in enumerate(body[:-1]):
            if word not in names or body[i + 1] != "(" or (i and body[i - 1] == "."):
                continue
            local = module + "-" + word
            if local in names[word]:
                callees.add(local)
            elif len(names[word]) == 1:
                callees.update(names[word])
            else:
                raise ValueError(f"{name} has ambiguous callee {word}")
        edges[name] = callees
    return edges


def reachable(edges, start):
    seen = set()
    todo = [start]
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(edges[name])
    return seen


def recursive_groups(edges):
    callers = {name: set() for name in edges}
    for name, targets in edges.items():
        for target in targets:
            callers[target].add(name)
    seen = set()
    for name in sorted(edges):
        if name in seen:
            continue
        group = reachable(edges, name) & reachable(callers, name)
        seen.update(group)
        if len(group) > 1 or name in edges[name]:
            yield group


def ranks(group, edges, bodies):
    same = {}
    for name in group:
        body = bodies[name]
        spends = any(body[i:i + 5] == ["let", "budget", "=", "descend", "("]
                     for i in range(len(body)))
        same[name] = set() if spends else edges[name] & group
    rank = {}
    for name in TopologicalSorter(same).static_order():
        rank[name] = max((rank[child] + 1 for child in same[name]), default=0)
    return rank


def measures(functions):
    args, bodies = {}, {}
    for name, params, body in functions:
        if name in bodies:
            raise ValueError(f"duplicate parser function {name}")
        args[name] = " ".join(p if p == "budget" else "_" for p in params)
        bodies[name] = body
    edges = dependencies(bodies)
    for group in sorted(recursive_groups(edges), key=lambda g: (len(g), min(g))):
        rank = ranks(group, edges, bodies)
        stride = max(rank.values()) + 1
        for name in sorted(group):
            yield f"""abbrev pub {name}-size {{𝓁}} : parser_frames.{name}-size-type {{𝓁}}
{name}-size {args[name]} = {stride} * budget + {rank[name]}
"""


def generate(src):
    paths = [src / "parser.rt", *sorted((src / "parser").glob("*.rt"))]
    functions = (
        function
        for path in paths if path.name != "dispatch.rt"
        for function in definitions(path.relative_to(src).with_suffix("").as_posix(), path.read_text())
    )
    return "\n".join(measures(functions))


def main():
    parser = argparse.ArgumentParser(description="Generate candidate recursion measures for the Rattle parser.")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    sizes = generate(ROOT / "src")
    if not args.check:
        print(sizes, end="")
    elif not sizes or sizes not in (ROOT / "proofs/Invariants.antt").read_text():
        raise SystemExit("regenerate parser measures with tools/gen_parser_sizes.py")


if __name__ == "__main__":
    main()
