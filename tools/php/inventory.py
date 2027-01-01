import argparse
import hashlib
import os
import re
import subprocess
import tempfile
import xml.etree.ElementTree as ET
from pathlib import Path

from reference import check_reference

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "crates/seedbed_php/grammar"
GRAMMAR = "f108f2c2ff4c98c68b6478e7fbdebc16d8afb8bbbc3ae6079e5b285b448dac0c"
LICENSE = "509aeb3be64e428d7e0004ce224620ab01bf94adaacefbb449611939df56bc5b"
SNAPSHOTS = {
    "symbols.tsv": "37a93fe0b1c80faffd014177c0bfd121ca5b56002b45fcb50b16d7840b7ff8e4",
    "productions.tsv": "a1dcdde8724a6ff2b1831bf8d30796963caa966b0371f4994b7da0640e0b97bd",
    "NOTICE": "c0aa86b40f5bde56114df1b5ce3e82764588dcc80968f0bcb638f1e6be16d1b3",
}
SYMBOLS = "id\tname\tdisplay\ttoken\ttype\tprecedence\tassociativity\tusefulness"
PRODUCTIONS = "rule\ttable\tline\tlhs\trhs\tpercent_prec"


def pinned(path: Path, expected: str) -> bytes:
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"{path} differs from PHP 8.5.3")
    return data


def array(c: str, name: str, size: int) -> list[int]:
    match = re.search(rf"\b{name}\[\]\s*=\s*\{{([^}}]+)\}};", c)
    if not match:
        raise ValueError(f"missing Bison array {name}")
    values = [int(x) for x in match[1].split(",")]
    if len(values) != size:
        raise ValueError(f"unexpected length for {name}")
    return values


def symbols(xml: ET.Element, c: str) -> tuple[bytes, dict[str, str], dict[str, int]]:
    enum = c.split("enum zendtokentype\n  {", 1)[1].split("};", 1)[0]
    names = {int(n): k for k, n in re.findall(r"^ +(\w+) = (\d+)", enum, re.M)}
    translate = array(c, "yytranslate", 413)
    declared = set()
    elements = list(xml.findall("grammar/terminals/terminal"))
    elements.append(ET.Element("terminal", {
        "symbol-number": "2", "token-number": "257", "name": '"invalid token"', "usefulness": "reserved",
    }))
    elements.extend(xml.findall("grammar/nonterminals/nonterminal"))
    elements.sort(key=lambda e: int(e.attrib["symbol-number"]))
    aliases = {}
    ids = {}
    rows = [SYMBOLS]
    for i, element in enumerate(elements):
        x = element.attrib
        if int(x["symbol-number"]) != i or (i < 185) != ("token-number" in x):
            raise ValueError(f"unexpected symbol at index {i}")
        display = x["name"]
        name = display
        if i < 185:
            token = int(x["token-number"])
            if not 0 <= token < len(translate) or translate[token] != i:
                raise ValueError(f"inconsistent translation for {display}")
            declared.add(token)
            name = names.get(token, display)
        if name in ids or display in aliases or len(name.split()) != 1:
            raise ValueError(f"ambiguous symbol {display}")
        ids[name] = i
        aliases[display] = name
        rows.append("\t".join((str(i), name, display, x.get("token-number", "-"), x.get("type") or "-",
                               x.get("prec", "-"), x.get("assoc", "-"), x["usefulness"])))
    if len(ids) != 374:
        raise ValueError("unexpected PHP symbol count")
    if any(value != 2 for i, value in enumerate(translate) if i not in declared):
        raise ValueError("unassigned token does not translate to invalid")
    return ("\n".join(rows) + "\n").encode(), aliases, ids


def productions(xml: ET.Element, c: str, aliases: dict[str, str], ids: dict[str, int]) -> bytes:
    left = array(c, "yyr1", 636)
    sizes = array(c, "yyr2", 636)
    lines = array(c, "yyrline", 636)
    rows = [PRODUCTIONS]
    for i, rule in enumerate(xml.findall("grammar/rules/rule")):
        if int(rule.attrib["number"]) != i or rule.attrib["usefulness"] != "useful":
            raise ValueError(f"unexpected rule at index {i}")
        lhs = aliases[rule.findtext("lhs")]
        rhs = [aliases[x.text] for x in rule.findall("rhs/symbol")]
        override = aliases[rule.attrib["percent_prec"]] if "percent_prec" in rule.attrib else "-"
        if ids[lhs] != left[i + 1] or len(rhs) != sizes[i + 1]:
            raise ValueError(f"inconsistent Bison reduction {i}")
        if (not rhs) != (rule.find("rhs/empty") is not None):
            raise ValueError(f"missing or spurious empty marker at {i}")
        rows.append(f"{i}\t{i + 1}\t{lines[i + 1]}\t{lhs}\t{' '.join(rhs) or '%empty'}\t{override}")
    if len(rows) != 636:
        raise ValueError("unexpected PHP production count")
    return ("\n".join(rows) + "\n").encode()


def render(source: Path) -> tuple[dict[str, bytes], ET.Element]:
    grammar = pinned(source / "Zend/zend_language_parser.y", GRAMMAR)
    license_text = pinned(source / "Zend/LICENSE", LICENSE)
    env = dict(os.environ, LC_ALL="C")
    version = subprocess.check_output(["bison", "--version"], env=env, text=True).splitlines()[0]
    if version != "bison (GNU Bison) 3.8.2":
        raise ValueError(f"expected GNU Bison 3.8.2, got {version}")
    with tempfile.TemporaryDirectory() as folder:
        directory = Path(folder)
        (directory / "zend_language_parser.y").write_bytes(grammar)
        subprocess.run(["bison", "--xml=zend.xml", "-o", "zend.c", "zend_language_parser.y"],
                       cwd=directory, env=env, check=True)
        xml = ET.parse(directory / "zend.xml").getroot()
        c = (directory / "zend.c").read_text()
    if xml.get("version") != "3.8.2" or len(xml.findall("automaton/state")) != 1205:
        raise ValueError("unexpected Bison report")
    table, aliases, ids = symbols(xml, c)
    notice = grammar[grammar.index(b"/*"):grammar.index(b"*/") + 2]
    return {
        "symbols.tsv": table,
        "productions.tsv": productions(xml, c, aliases, ids),
        "NOTICE": (b"This product includes the Zend Engine, freely available at http://www.zend.com\n\n"
                   + notice + b"\n\n" + license_text),
    }, xml


def main() -> None:
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", type=Path, metavar="PHP_SOURCE")
    mode.add_argument("--compare", type=Path, metavar="PHP_SOURCE")
    args = parser.parse_args()
    if args.write or args.compare:
        source = args.write or args.compare
        if not (source / "Zend/zend_language_parser.y").is_file():
            parser.error("set PHP_SOURCE to the PHP 8.5.3 source directory")
        generated, xml = render(source)
        if {name: hashlib.sha256(data).hexdigest() for name, data in generated.items()} != SNAPSHOTS:
            raise ValueError("unexpected PHP inventory, check Bison and the generator")
        if args.write:
            OUT.mkdir(exist_ok=True)
            for name, data in generated.items():
                (OUT / name).write_bytes(data)
                print(hashlib.sha256(data).hexdigest(), name)
        else:
            for name, data in generated.items():
                if data != (OUT / name).read_bytes():
                    raise ValueError(f"{name} differs from GNU Bison 3.8.2")
            check_reference(xml, ROOT / "lean")
    for name, expected in SNAPSHOTS.items():
        pinned(OUT / name, expected)
    print("PHP 8.5.3 grammar, 185 terminal slots, 189 nonterminals, 635 rules including accept")


if __name__ == "__main__":
    main()
