"""Audit explicit Rattle contracts. The Rattle build checks their proofs."""

from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
VERIFIED = "verified { History.Verified source.now result }"
ENTRIES = {
    "tokenize": (
        "grammar { (ts : List types.lexer-Token) → (result ≡ ts) ↔ Tokens.Scan source.now ts }",
        "layout { Coverage.Full result (length source.now) }",
    ),
    "tokenize_checked": (
        "grammar { (ts : Option (List types.lexer-Token)) → (result ≡ ts) ↔ specs.CheckedTokens source.now ts }",
        "complete { (ts : List types.lexer-Token) × result ≡ Some ts × Tokens.Scan source.now ts }",
    ),
    "parse": (
        "grammar { (out : Program.Output) → (result ≡ out) ↔ Program.Parse source.now out }",
        VERIFIED,
    ),
    "parse_checked": (
        "grammar { (out : Program.Output) → (result ≡ out) ↔ Checked.Read source.now out }",
        "language { Checked.Language source.now result }",
        VERIFIED,
    ),
    "check_tokens": ("{ (result ≡ true) ↔ specs.Stream tokens.now size }",),
    "check": ("{ (result ≡ true) ↔ specs.File nodes.now size }",),
}


def functions(source):
    # Test modules have their closing brace in column zero.
    source = re.sub(r"(?ms)^#\[cfg\(test\)\]\nmod tests \{\n.*?^\}$", "", source)
    source = re.sub(r"//[^\n]*", "", source)
    aliases = {alias: module for module, alias in re.findall(
        r"^ghost \{ use Rattle\.seedbed_php\.specs\.(\w+) as (\w+) \};$", source, re.M
    )}
    headers = re.compile(
        r"^( *)#\[total\]\n\1(pub(?:\(\w+\))? )?fn (\w+)\([^{}\n]*\n"
        r"((?:\1 +[^\n]*\n)*)\1\{$", re.M
    )
    seen = []
    for _, visibility, name, head in headers.findall(source):
        seen.append((name, visibility == "pub "))
        if not re.search(r"^ +ensures\b", head, re.M):
            raise ValueError(f"{name} needs a postcondition")
        if visibility == "pub ":
            if re.search(r"\b(requires|total_if|panics_only_if)\b", head):
                raise ValueError(f"conditional entry point {name}")
            head = re.sub(r"\b(\w+)\.", lambda m: aliases.get(m[1], m[1]) + ".", head)
            clauses = {" ".join(c.split()) for c in re.findall(r"^ +ensures (.+)$", head, re.M)}
            for clause in ENTRIES.get(name, ()):
                if clause not in clauses:
                    raise ValueError(f"{name} needs ensures {clause}")
    if [name for name, _ in seen] != re.findall(r"\bfn\s+(\w+)\b", source):
        raise ValueError("unrecognized function header or missing #[total]")
    return seen


def main():
    public = []
    count = 0
    for path in sorted((ROOT / "src").rglob("*.rt")):
        try:
            rows = functions(path.read_text())
        except ValueError as error:
            raise SystemExit(f"{path}: {error}") from error
        public.extend(name for name, exported in rows if exported)
        count += len(rows)
    if sorted(public) != sorted(ENTRIES):
        raise SystemExit(f"unexpected PHP library entry points: {sorted(public)}")
    for folder in ("specs", "proofs"):
        for path in (ROOT / folder).rglob("*.antt"):
            if re.search(r"\b(sorry|axiom|admit|assume|postulate)\b", path.read_text()):
                raise SystemExit(f"check for an unproved assumption in {path}")
    print(f"{count} total functions with postconditions, {len(public)} unconditional entry points")


if __name__ == "__main__":
    main()
