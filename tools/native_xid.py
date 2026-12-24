import re

INSIDE = "XidCertificate-inside"
COVERED = "XidCertificate-covered"
COUNTS = {INSIDE: 2, COVERED: 0, "Proofs-Lexical-fits": 3, "ordered": 2}
IMPORTS = """from ml.Aeneas.Std.Array.Array use Array-make, Array-make_val
from ml.Base.Prop use El-prop
from std.Path use ap, ◌∙◌"""
ARRAYS = """abbrev Word32 : Type 0
Word32 = UScalar UScalarTy-U32-con

abbrev words : Coded (Prod Word32 Word32)
words = Prod-coded Word32 ⦃cα = UScalar-coded {ty = UScalarTy-U32-con}⦄
    Word32 ⦃cβ = UScalar-coded {ty = UScalarTy-U32-con}⦄

abbrev ranges : List (Prod Word32 Word32) → closed-108d386c1fc5
ranges = List-map ⦃cβ = Prod-coded ℕ ⦃cα = ℕ_coded⦄ ℕ ⦃cβ = ℕ_coded⦄⦄
    (λ r. (UScalar-val {ty = UScalarTy-U32-con} r.0, UScalar-val {ty = UScalarTy-U32-con} r.1))

reveal : (n : UScalar UScalarTy-Usize-con) (xs : List (Prod Word32 Word32))
    (h : El (Eqᵖ ℕ (List-length xs) (UScalar-val {ty = UScalarTy-Usize-con} n))) →
    Spec-table_ranges {n = n} (Array-make ⦃cα = words⦄ n xs h) ≡ ranges xs
reveal n xs h =
    let m = UScalar-val {ty = UScalarTy-Usize-con} n in
    let p = ≡ᵖ_elim ℕ ℕ_coded (List-length xs) m h in
    let q = El-prop (Eqᵖ ℕ (List-length xs) m) h (≡ᵖ_intro ℕ (List-length xs) m p) in
    ap (λ e. Spec-table_ranges {n = n} (Array-make ⦃cα = words⦄ n xs e)) q ∙
        ap ranges (Array-make_val (Prod Word32 Word32) words n xs p)"""


def tables(program):
    result = [ARRAYS]
    for block in program.split("\n\n"):
        match = re.match(r"unfoldable pub (xid_(?:start|continue)_\d) :", block)
        if not match:
            continue
        name = match[1]
        body = block.split(f"\n{name} =\n")[1]
        lets, array = body.split("  Array-make ")
        make, items = array.split("\n", 1)
        n = make.split()[-1]
        values, size = items.rsplit("\n", 1)
        result.append(f"""abbrev raw-{name} : List (Prod Word32 Word32)
raw-{name} =
{lets}{values}

abbrev pub rows-{name} : closed-108d386c1fc5
rows-{name} = ranges raw-{name}

pub read-{name} : Spec-table_ranges {{n = {n}}} {name} ≡ rows-{name}
unfolding {name}
read-{name} = reveal {n} raw-{name} {size.strip()}""")
    if len(result) != 16:
        raise ValueError("expected 15 XID tables")
    return "\n\n".join(result)


def parameterize(name, block):
    signature, body = block.split("\n", 1)
    prefix = f"abbrev pub {name} : "
    if not signature.startswith(prefix) or body.count("Nat-ble") != COUNTS[name]:
        raise ValueError(f"unexpected comparison in {name}")
    arguments, expression = body.split(" =", 1)
    args = arguments.removeprefix(name + " ")
    statement = signature.removeprefix(prefix)
    if not statement.endswith(" → Bool") or not body.startswith(name + " "):
        raise ValueError(f"unexpected definition of {name}")
    expression = expression.replace("Nat-ble", "le")
    if name == COVERED:
        if expression.count(INSIDE) != 1:
            raise ValueError("unexpected XID coverage test")
        expression = expression.replace(INSIDE, f"using-{INSIDE} le")
    helper = f"""abbrev using-{name} : (ℕ → ℕ → Bool) → {statement}
using-{name} le {args} ={expression}"""
    if name == INSIDE:
        return helper

    def apply(term):
        return f"Bool-beq ({term}) true" if name == COVERED else term

    left = apply(f"{name} {args}")
    right = apply(f"using-{name} (λ x y. Nat-ble_native x y 1) {args}")
    path = apply(f"using-{name} (λ x y. Nat-ble_native x y i) {args}")
    inputs = statement.removesuffix(" → Bool")
    return f"""{helper}

compare-{name} : {inputs} → ({left}) ≡ ({right})
compare-{name} {args} = λ i. {path}"""


def certificate(name, block):
    signature, _ = block.split("\n" + name + " =\n", 1)
    goal = " ".join(signature.split("\nunfolding ")[0].split())
    inputs = signature.split("\nunfolding ")[1].split()
    fast = "(λ x y. Nat-ble_native x y 1)"
    if name.endswith("-aux1"):
        match = re.fullmatch(r"◌≡◌ \{0\} \{A = Bool\} \(Bool-beq \(XidCertificate-covered (.+)\) true\) true",
                             goal.partition(" : ")[2])
        if not match:
            raise ValueError(f"unexpected coverage certificate {name}")
        x, y, z = inputs
        append = "List-append ⦃cα = Prod-coded ℕ ⦃cα = ℕ_coded⦄ ℕ ⦃cβ = ℕ_coded⦄⦄"
        term = f"""compare-{COVERED} {match[1]} ∙
    (λ i. Bool-beq (using-{COVERED} {fast}
        ({append} (read-{x} i) (read-{y} i)) (read-{z} i)) true)"""
    else:
        match = re.fullmatch(r"El \(Eqᵖ \{0\} Bool \((ordered|Proofs-Lexical-fits) (.+)\) true\)",
                             goal.partition(" : ")[2])
        if not match:
            raise ValueError(f"unexpected range certificate {name}")
        x, = inputs
        bounds = " ".join(match[2].split()[:1 if match[1] == "ordered" else 2])
        term = f"""≡ᵖ_intro Bool ({match[1]} {match[2]}) true (compare-{match[1]} {match[2]} ∙
    ap (using-{match[1]} {fast} {bounds}) read-{x})"""
    return f"{signature}\n{name} =\n  {term}"


def accelerate(text, program):
    blocks = [IMPORTS]
    replaced = set()
    for block in text.split("\n\n"):
        name = block.partition(" :")[0].removeprefix("abbrev ").removeprefix("pub ")
        if name == "Proofs-Lexical-fits":
            blocks.append(tables(program))
        if name in COUNTS:
            blocks.append(block)
            block = parameterize(name, block)
        elif re.fullmatch(r"Spec-(?:start|continue)_\d-proof_1_1-proof_1_[12]|"
                          r"Spec-start-sub_continue-proof_1_1-proof_1_\d-aux1", name):
            block = certificate(name, block)
            replaced.add(name)
        blocks.append(block)
    if len(replaced) != 37:
        raise ValueError(f"expected 37 XID range certificates, found {len(replaced)}")
    return "\n\n".join(blocks)
