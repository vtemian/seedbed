"""Read the CPython PEG grammar and select rules reachable from file."""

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
