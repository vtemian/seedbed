"""Read and analyze the CPython PEG grammar."""

from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path

START = "file"
HEADER = re.compile(r"^([a-z_][a-z0-9_]*)(\[[^\]]*\])?\s*(\(memo\))?\s*:(.*)$")
SECTION = re.compile(r"^# ([A-Z][A-Za-z &]+)$")
WORD = re.compile(r"[a-z_][a-z0-9_]*")


@dataclass(frozen=True)
class Rule:
    name: str
    section: str
    memo: bool
    line: int
    text: str


def strip_actions(text: str) -> str:
    out: list[str] = []
    depth = 0
    quote = ""
    for char in text:
        if quote:
            quote = "" if char == quote else quote
            continue
        if depth == 0 and char in "'\"":
            quote = char
        elif char == "{":
            depth += 1
        elif char == "}":
            depth -= 1
        elif depth == 0:
            out.append(char)
    return "".join(out)


def strip_comment(line: str) -> str:
    quote = ""
    for index, char in enumerate(line):
        if quote:
            quote = "" if char == quote else quote
        elif char in "'\"":
            quote = char
        elif char == "#":
            return line[:index]
    return line


def read_rules(path: Path) -> list[Rule]:
    rules: list[Rule] = []
    section = "Start"
    name = ""
    memo = False
    start = 0
    body: list[str] = []
    for number, raw in enumerate(path.read_text().splitlines(), start=1):
        heading = SECTION.match(raw)
        header = HEADER.match(raw)
        if (heading or header) and name:
            rules.append(Rule(name, current, memo, start, "\n".join(body).rstrip()))
            name = ""
        if heading:
            section = heading.group(1).strip().title()
        elif header:
            name, memo, start, current = header.group(1), bool(header.group(3)), number, section
            body = [raw]
        elif name and not raw.startswith("#"):
            body.append(raw)
    if name:
        rules.append(Rule(name, current, memo, start, "\n".join(body).rstrip()))
    return rules


def references(rule: Rule, names: set[str]) -> set[str]:
    lines = [strip_comment(line) for line in rule.text.splitlines()]
    text = strip_actions("\n".join(lines).split(":", 1)[1])
    text = re.sub(r"[a-z_][a-z0-9_]*(\[[^\]]*\])?=", "", text)
    return {word for word in WORD.findall(text) if word in names}


def required(rules: list[Rule]) -> list[Rule]:
    kept = {rule.name: rule for rule in rules if not rule.name.startswith("invalid_")}
    names = set(kept)
    seen: set[str] = set()
    stack = [START]
    while stack:
        name = stack.pop()
        if name in seen:
            continue
        seen.add(name)
        stack.extend(references(kept[name], names) - seen)
    return [rule for rule in rules if rule.name in seen]


LEXEME = re.compile(r"\s+|'[^']*'|\"[^\"]*\"|[A-Za-z_][A-Za-z0-9_]*(\[[^\]]*\])?\s*=(?!=)|[A-Za-z_][A-Za-z0-9_]*|&&|.")


@dataclass(frozen=True)
class Node:
    kind: str
    value: str
    items: tuple[Node, ...]


def node(kind: str, value: str = "", items: tuple[Node, ...] = ()) -> Node:
    return Node(kind, value, items)


def drop_actions(text: str) -> str:
    out: list[str] = []
    depth = 0
    quote = ""
    for char in text:
        if quote:
            quote = "" if char == quote else quote
            if depth == 0:
                out.append(char)
        elif char in "'\"":
            quote = char
            if depth == 0:
                out.append(char)
        elif char == "{":
            depth += 1
        elif char == "}":
            depth -= 1
        elif depth == 0:
            out.append(char)
    return "".join(out)


def lexemes(rule: Rule) -> list[str]:
    lines = [strip_comment(line) for line in rule.text.splitlines()]
    header = HEADER.match(lines[0])
    if header is None:
        raise ValueError(f"no header for {rule.name}")
    body = drop_actions("\n".join([header.group(4), *lines[1:]]))
    words = [match.group(0) for match in LEXEME.finditer(body)]
    return [word for word in words if word.strip() and not word.endswith("=")]


class Reader:
    def __init__(self, words: list[str], name: str) -> None:
        self.words = words
        self.index = 0
        self.name = name

    def peek(self) -> str:
        return self.words[self.index] if self.index < len(self.words) else ""

    def take(self, word: str = "") -> str:
        found = self.peek()
        if word and found != word:
            raise ValueError(f"{self.name}: expected {word!r}, found {found!r} at {self.index}")
        self.index += 1
        return found

    def choice(self) -> list[list[Node]]:
        if self.peek() == "|":
            self.take()
        alts = [self.alternative()]
        while self.peek() == "|":
            self.take()
            alts.append(self.alternative())
        return alts

    def alternative(self) -> list[Node]:
        items: list[Node] = []
        while self.peek() not in ("", "|", ")", "]"):
            items.append(self.item())
        if not items:
            raise ValueError(f"{self.name}: empty alternative")
        return items

    def item(self) -> Node:
        word = self.peek()
        if word == "~":
            self.take()
            return node("cut")
        if word in ("&", "!", "&&"):
            self.take()
            kind = {"&": "ahead", "!": "notAhead", "&&": "forced"}[word]
            return node(kind, items=(self.atom(),))
        if word == "[":
            self.take()
            inner = self.choice()
            self.take("]")
            return node("opt", items=(group(inner),))
        first = self.atom()
        suffix = self.peek()
        if suffix == "." and self.words[self.index + 1] not in ("", "|", ")", "]"):
            self.take()
            element = self.atom()
            self.take("+")
            return node("gather", items=(first, element))
        if suffix in ("*", "+", "?"):
            self.take()
            return node({"*": "star", "+": "plus", "?": "opt"}[suffix], items=(first,))
        return first

    def atom(self) -> Node:
        word = self.take()
        if word == "(":
            inner = self.choice()
            self.take(")")
            return group(inner)
        if word[0] in "'\"":
            return node("string", word)
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", word):
            return node("name", word)
        raise ValueError(f"{self.name}: unexpected {word!r}")


def group(alts: list[list[Node]]) -> Node:
    return node("group", items=tuple(node("alt", items=tuple(alt)) for alt in alts))


def parse_rule(rule: Rule) -> list[list[Node]]:
    reader = Reader(lexemes(rule), rule.name)
    alts = reader.choice()
    if reader.peek():
        raise ValueError(f"{rule.name}: trailing {reader.peek()!r}")
    return alts


def is_invalid(item: Node) -> bool:
    return item.kind == "name" and item.value.startswith("invalid_")


def mentions_invalid(item: Node) -> bool:
    return is_invalid(item) or any(mentions_invalid(child) for child in item.items)


def keep(alt: list[Node] | tuple[Node, ...]) -> bool:
    return not any(mentions_invalid(item) for item in alt)


SOFT_KEYWORDS = {"match", "case", "type", "_"}
NAMED_TOKENS = {"ENDMARKER": "EndOfFile"}
NEVER_TOKENS = {"TYPE_COMMENT"}


def token_kinds(text: str, tokens: str) -> tuple[dict[str, str], dict[str, str]]:
    body = text[text.index("pub enum TokenKind") :]
    body = body[: body.index("}")]
    kinds = re.findall(r"^\s*([A-Z][A-Za-z]*),", body, re.MULTILINE)
    lower = {kind.lower(): kind for kind in kinds}
    operators: dict[str, str] = {}
    names: dict[str, str] = dict(NAMED_TOKENS)
    for raw in tokens.splitlines():
        parts = raw.split()
        if not parts or parts[0].startswith("#"):
            continue
        kind = lower.get(parts[0].replace("_", "").lower())
        if kind is None:
            continue
        if len(parts) == 2:
            operators[parts[1].strip("'")] = kind
        else:
            names.setdefault(parts[0], kind)
    for kind in kinds:
        if kind.startswith("Kw"):
            operators[kind[2:].lower() if kind[2:] not in ("True", "False", "None") else kind[2:]] = kind
    return operators, names


def first_names(item: Node, nullable: set[str]) -> tuple[set[str], bool]:
    if item.kind == "name":
        return {item.value}, item.value in nullable
    if item.kind == "string":
        return set(), False
    if item.kind == "cut":
        return set(), False
    if item.kind in ("ahead", "notAhead", "forced"):
        return set(), True
    if item.kind in ("opt", "star"):
        return first_names(item.items[0], nullable)[0], True
    if item.kind == "plus":
        return first_names(item.items[0], nullable)[0], False
    if item.kind == "gather":
        return first_names(item.items[1], nullable)[0], False
    names: set[str] = set()
    empty = False
    for alt in item.items:
        found, alt_empty = first_of(list(alt.items), nullable)
        names |= found
        empty = empty or alt_empty
    return names, empty


def first_of(items: list[Node], nullable: set[str]) -> tuple[set[str], bool]:
    names: set[str] = set()
    for item in items:
        found, empty = first_names(item, nullable)
        names |= found
        if not empty:
            return names, False
    return names, True


def first_graph(parsed: dict[str, list[list[Node]]]) -> dict[str, set[str]]:
    nullable: set[str] = set()
    changed = True
    while changed:
        changed = False
        for name, alts in parsed.items():
            if name not in nullable and any(first_of(alt, nullable)[1] for alt in alts):
                nullable.add(name)
                changed = True
    graph: dict[str, set[str]] = {}
    for name, alts in parsed.items():
        names: set[str] = set()
        for alt in alts:
            names |= first_of(alt, nullable)[0]
        graph[name] = {target for target in names if target in parsed}
    return graph


def components(graph: dict[str, set[str]]) -> list[set[str]]:
    index: dict[str, int] = {}
    low: dict[str, int] = {}
    stack: list[str] = []
    found: list[set[str]] = []

    def visit(name: str) -> None:
        index[name] = low[name] = len(index)
        stack.append(name)
        for target in sorted(graph[name]):
            if target not in index:
                visit(target)
                low[name] = min(low[name], low[target])
            elif target in stack:
                low[name] = min(low[name], index[target])
        if low[name] == index[name]:
            part: set[str] = set()
            while True:
                top = stack.pop()
                part.add(top)
                if top == name:
                    break
            found.append(part)

    for name in graph:
        if name not in index:
            visit(name)
    return found


def cycles(graph: dict[str, set[str]], part: set[str], start: str) -> list[list[str]]:
    out: list[list[str]] = []

    def walk(path: list[str]) -> None:
        for target in sorted(graph[path[-1]] & part):
            if target == start:
                out.append(list(path))
            elif target not in path:
                walk([*path, target])

    walk([start])
    return out


def leaders(graph: dict[str, set[str]]) -> dict[str, str]:
    chosen: dict[str, str] = {}
    for part in components(graph):
        if len(part) > 1:
            candidates = set(part)
            for start in part:
                for cycle in cycles(graph, part, start):
                    candidates -= part - set(cycle)
            if not candidates:
                raise ValueError(f"no leader for {sorted(part)}")
            leader = min(candidates)
            chosen.update(dict.fromkeys(part, leader))
        else:
            (name,) = part
            if name in graph[name]:
                chosen[name] = name
    return chosen


def recursion_leaders(every: list[Rule]) -> dict[str, str]:
    # The parser generator identifies recursion before dropping invalid alternatives.
    return leaders(first_graph({rule.name: parse_rule(rule) for rule in every}))


def may_stay(item: Node, rules: set[str]) -> bool:
    if item.kind == "name":
        return item.value in rules
    if item.kind in ("string", "forced"):
        return False
    if item.kind in ("cut", "opt", "star", "ahead", "notAhead"):
        return True
    if item.kind in ("plus", "gather"):
        return may_stay(item.items[-1], rules)
    return any(all(may_stay(child, rules) for child in alt.items) for alt in item.items if keep(alt.items))


def left_calls(item: Node, rules: set[str]) -> set[str]:
    if item.kind == "name":
        return {item.value} & rules
    if item.kind in ("string", "forced", "cut"):
        return set()
    if item.kind == "gather":
        found = left_calls(item.items[1], rules)
        return found | left_calls(item.items[0], rules) if may_stay(item.items[1], rules) else found
    if item.kind in ("opt", "star", "plus", "ahead", "notAhead"):
        return left_calls(item.items[0], rules)
    found: set[str] = set()
    for alt in item.items:
        if keep(alt.items):
            found |= left_calls_of(alt.items, rules)
    return found


def left_calls_of(items: tuple[Node, ...] | list[Node], rules: set[str]) -> set[str]:
    found: set[str] = set()
    for item in items:
        found |= left_calls(item, rules)
        if not may_stay(item, rules):
            break
    return found


def ranks(rules: list[Rule], chosen: dict[str, str]) -> dict[tuple[str, bool], int]:
    names = {rule.name for rule in rules}
    lead = {name: chosen.get(name) for name in names}
    calls = {
        rule.name: set().union(*(left_calls_of(alt, names) for alt in parse_rule(rule) if keep(alt)))
        for rule in rules
    }

    def seeded(name: str, mode: bool, other: str) -> bool:
        return (lead[name] == name and other == name) or (mode and lead[name] == other)

    def after(name: str, mode: bool, other: str) -> bool:
        found = lead[other]
        return found is not None and seeded(name, mode, found)

    edges = {
        (name, mode): [(other, after(name, mode, other)) for other in calls[name] if not seeded(name, mode, other)]
        for name in names
        for mode in (False, True)
    }
    found: dict[tuple[str, bool], int] = {}
    order = sorted(edges)
    while len(found) < len(order):
        ready = [key for key in order if key not in found and all(edge in found for edge in edges[key])]
        if not ready:
            raise ValueError("a rule can call itself at the same position without a seed")
        for key in ready:
            found[key] = max((found[edge] + 1 for edge in edges[key]), default=0)
    return found


def advancing(rules: list[Rule]) -> set[str]:
    names = {rule.name for rule in rules}
    alts = {rule.name: [alt for alt in parse_rule(rule) if keep(alt)] for rule in rules}
    found = set(names)
    while True:
        staying = names - found
        kept = {
            name
            for name in found
            if not any(all(may_stay(item, staying) for item in alt) for alt in alts[name])
        }
        if kept == found:
            return found
        found = kept
