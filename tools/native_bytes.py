PRELUDE = """from Prim.Native.Nat use ℕ, suc, ◌≤◌
from ml.Aeneas.Std.Scalar.Core use UScalar-coded, UScalar-of_nat_core, UScalarTy-U8-con
from ml.Base.Data use Bool, Bool-coded, Prod-coded
from ml.Base.Nat use Nat-ble, Nat-pow
from ml.Init.Prelude use Option as Maybe, Option-coded, Option-none-con, Option-some-con, Nat-le_of_ble-eq_true
use ml.SeedbedPython.FunsPart001 as parser
use ml.SeedbedPython.FunsPart023 as lexer
use ml.SeedbedPython.Types as model
use Rattle.seedbed_python.types as rt
use Rattle.seedbed_python.specs.Projection as project
use Rattle.seedbed_python.specs.Strings as strings
from Rattle.core.specs.Text.Char use is_ascii_alphabetic
from Rattle.seedbed_python.specs.ByteCases use Table, Linked, link
from Rattle.seedbed_python.specs.ByteTests use Byte, byte
from Rattle.seedbed_python.specs.Lines use whitespace
from Rattle.seedbed_python.specs.Numbers use base, hex
from RattleGenerated.Prelude use Option, None, Some, eqb, leb, true, ◌&&◌, ◌||◌
from std.Path use refl, ◌≡◌

abbrev continuation : ℕ → Bool
continuation n = leb 128 n && leb n 191

abbrev brace : ℕ → Bool
brace n = eqb n 123 || eqb n 125

abbrev encode : {A B : Type 0} → (A → B) → Option A → Maybe B
encode f None = Option-none-con
encode f (Some x) = Option-some-con (f x)

abbrev radix : rt.lexer-number-Radix → model.Radix
radix rt.lexer-number-Radix.Binary = model.Radix-binary-con
radix rt.lexer-number-Radix.Octal = model.Radix-octal-con
radix rt.lexer-number-Radix.Decimal = model.Radix-decimal-con
radix rt.lexer-number-Radix.Hex = model.Radix-hex-con

abbrev literal : rt.lexer-string-Literal → model.seedbed_python-lexer-string-Literal
literal rt.lexer-string-Literal.Text = model.Literal-text-con
literal rt.lexer-string-Literal.Bytes = model.Literal-bytes-con

abbrev Mode : Type 0
Mode = rt.lexer-interpolated_string-Interpolation

abbrev mode : Mode → model.Interpolation
mode rt.lexer-interpolated_string-Interpolation.Format = model.Interpolation-format-con
mode rt.lexer-interpolated_string-Interpolation.Template = model.Interpolation-Template-con

abbrev small : (n : ℕ) → Nat-ble (suc n) (Nat-pow 2 8) ≡ true → Byte
small n ok = UScalar-of_nat_core {ty = UScalarTy-U8-con} n
    (record { out = (Nat-le_of_ble-eq_true (suc n) (Nat-pow 2 8) ok).out })
"""

BOOL = ("Bool", "Bool-coded", "(λ x. x)", "{}")
BYTE = ("ℕ", "(UScalar-coded {ty = UScalarTy-U8-con})", "byte", "small ({}) refl")
RADIX = ("(Option rt.lexer-number-Radix)", "(Option-coded ⦃cα = model.Radix-coded⦄)",
         "(project.optional project.lexer-number-Radix)", "encode radix ({})")
LITERAL = ("(Option rt.lexer-string-Literal)", "(Option-coded ⦃cα = model.seedbed_python-lexer-string-Literal-coded⦄)",
           "(project.optional project.lexer-string-Literal)", "encode literal ({})")
INTERPOLATION = ("(Option (Mode × Bool))",
                 "(Option-coded ⦃cα = Prod-coded model.Interpolation ⦃cα = model.Interpolation-coded⦄ Bool ⦃cβ = Bool-coded⦄⦄)",
                 "(project.optional (λ pair. (project.lexer-interpolated_string-Interpolation pair.0, pair.1)))",
                 "encode (λ p. (mode p.0, p.1)) ({})")

FUNCTIONS = (
    ("lexer/cursor", "fn is_blank(byte: u8) -> bool", "lexer.is_blank", "whitespace", BOOL),
    ("lexer/name", "fn is_continuation(byte: u8) -> bool", "lexer.is_continuation", "continuation", BOOL),
    ("parser/string", "fn is_letter(byte: u8) -> bool", "parser.is_letter", "is_ascii_alphabetic", BOOL),
    ("parser/string", "fn is_brace(byte: u8) -> bool", "parser.is_brace", "brace", BOOL),
    ("check", "fn is_hex_digit(byte: u8) -> bool", "lexer.seedbed_python-check-is_hex_digit", "hex", BOOL),
    ("lexer/number", "fn prefix_radix(byte: u8) -> Option<Radix>", "lexer.prefix_radix", "base", RADIX),
    ("lexer/string", "pub(super) fn prefix_letter(byte: u8) -> u8", "lexer.prefix_letter", "strings.letter", BYTE),
    ("lexer/string", "fn literal(prefix: u8) -> Option<Literal>", "lexer.seedbed_python-lexer-string-literal",
     "strings.literal", LITERAL),
    ("lexer/string", "pub(crate) fn interpolation(prefix: u8) -> Option<(Interpolation, bool)>",
     "lexer.interpolation", "strings.interpolation", INTERPOLATION),
)


CONSTANTS = {
    "is_blank": ("form_feed",),
    "prefix_letter": ("bytes", "seedbed_python-lexer-string-raw", "unicode", "format", "template"),
    "literal": ("seedbed_python-lexer-string-raw", "unicode", "bytes", "bytes-raw"),
    "interpolation": ("format", "format-raw", "template", "template-raw"),
}


def table(name, op, spec, output):
    result, code, project, witness = output
    args = f"{code} {project} {op}"
    unfold = ""
    if name in CONSTANTS:
        unfold = "\nunfolding " + " ".join(f"lexer.{k}" for k in CONSTANTS[name])
    cases = []
    for n in reversed(range(256)):
        value = witness.format(f"{spec} {n}")
        cases.append(f"((λ _. ({value}, refl, refl))")
    rows = ",\n     ".join(cases)
    return f"""
abbrev pub Exact-{name} : ℕ → {result} → Type 0
Exact-{name} = Linked {args}

table-{name} : Table {args} {spec}{unfold}
table-{name} =
    {rows},
     tt{")" * len(cases)}

pub exact-{name} : (i : ℕ) (v : {result}) → (i ≤ 255) × (v ≡ {spec} i) → Exact-{name} i v
exact-{name} = link {args} {spec} table-{name}
"""


def dispatch():
    cases = "((λ _. refl),\n     " * 256 + "tt" + ")" * 256
    return f"""from ml.Aeneas.Std.Primitives use Aeneas-Std-bind as bind
from ml.Aeneas.Std.Slice use Slice-index_usize
from ml.SeedbedPython.FunsPart023 use lex_token
from ml.SeedbedPython.Types use Lexer, closed-ea8581e486c2 as code
from Rattle.seedbed_python.specs.Comments use byte_code
from Rattle.seedbed_python.specs.Dispatch use route, convert
from Rattle.seedbed_python.specs.Stopped use Bytes
from std.Path use refl, ◌≡◌

pub dispatch : (src : Bytes) (s : Lexer) → lex_token src s ≡
    bind ⦃cα = byte_code⦄ ⦃cβ = code⦄ (Slice-index_usize ⦃cα = byte_code⦄ src s.pos) (route src s)
dispatch src s = convert _ (route src s) _
    {cases}
"""


def attach(target, paths):
    proofs = [PRELUDE]
    for file, signature, op, spec, output in FUNCTIONS:
        name, args = signature.split("fn ")[1].split("(", 1)
        proofs.append(table(name, op, spec, output))
        paths(target, file, name, signature, "ByteResults", f"Exact-{name}", f"exact-{name}", (),
              (args.split(":")[0],))
    (target / "specs/ByteResults.antt").write_text("".join(proofs))
    (target / "specs/DispatchTable.antt").write_text(dispatch())
