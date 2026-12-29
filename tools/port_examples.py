import re
from pathlib import Path

if __package__:
    from .check_grammar import python_lean_files
else:
    from check_grammar import python_lean_files


EXAMPLE = re.compile(r"^example\b", re.MULTILINE)
REPEATED = {
    "Proofs.Parser.KwGather": ("seedbed_python.parser", "gstep_mono"),
    "Proofs.Parser.LambdaParamsNode": ("seedbed_python.parser", "MeansO.mapM"),
}


def python_modules(lean, prefix):
    for path in sorted(python_lean_files(lean / prefix)):
        parts = path.relative_to(lean).with_suffix("").parts
        yield ".".join(parts), path


def pairs():
    for module, (namespace, local) in REPEATED.items():
        name = f"{namespace}.{local}"
        yield name, f"_private.{module}.0.{name}"


def separate(module, text):
    if module not in REPEATED:
        return text
    _, local = REPEATED[module]
    pattern = rf"^theorem {re.escape(local)} "
    updated, count = re.subn(pattern, f"private theorem {local} ", text, flags=re.MULTILINE)
    if count != 1:
        raise ValueError(f"expected exactly one declaration of {local} in {module}")
    return updated


def named(module, text):
    preamble, *examples = EXAMPLE.split(text)
    if not examples:
        return text, []
    namespaces = re.findall(r"^namespace (\S+)$", text, re.MULTILINE)
    if len(namespaces) != 1:
        raise ValueError(f"expected a single namespace in {module}")
    parts = [preamble]
    names = []
    for index, body in enumerate(examples, 1):
        name = f"case_{module.split('.')[-1]}_{index}"
        if not body.startswith(" :"):
            raise ValueError(f"unexpected example in {module}")
        statement, marker, proof = body.partition(":= by")
        if module.startswith("Spec.Lexical.") and "utf8_text " in statement:
            proof = proof.replace("decide +kernel", "rw [utf8_text, String.toList_ofList]; decide +kernel", 1)
        if "leading_whitespace" in statement and ".ok ⟨MAX_COLUMN + 1, MAX_COLUMN + 1⟩" in statement:
            proof = proof.replace("decide +kernel", "rfl", 1)
        parts.append(f"theorem {name}{statement}{marker}{proof}")
        names.append(f"{namespaces[0]}.{name}")
    return "".join(parts), names


def inventory(lean: Path):
    result = {}
    seen = set()
    for module, path in python_modules(lean, "Spec"):
        _, names = named(module, path.read_text())
        if names:
            if seen.intersection(names):
                raise ValueError(f"duplicate example name in {module}")
            seen.update(names)
            result[module] = names
    if not result:
        raise ValueError("no specification examples")
    return result
