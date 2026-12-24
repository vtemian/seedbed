import re
from pathlib import Path
from textwrap import indent

ALIASES = {
    "byte_at": "lexer.ascii.byte_at",
    "is_digit": "lexer.ascii.is_digit",
    "is_quote": "lexer.string.is_quote",
    "is_significant": "parser.is_significant",
    "text_is_loop": "parser.same_text_loop",
    "text_is": "parser.same_text",
}


def renames(src):
    return re.sub(r"\bcheck\.(" + "|".join(ALIASES) + r")\b", lambda m: ALIASES[m[1]], src)


def adapt(name, src):
    if name == "CheckBase":
        i = src.index("theorem bytesIn_of_le")
        return (
            src[:i]
            + """theorem padded_ascii (src : List Nat) (p e : Nat) (h : src.length ≤ p) :
    (Spec.Check.bytesIn src p e).all Spec.Check.isAscii = true := by
  simp [Spec.Check.bytesIn, List.drop_append, List.drop_eq_nil_of_le h, Spec.Check.isAscii]

"""
            + src[i:]
        )
    if name in ("CheckConv", "CheckFutureText"):
        i = src.index(
            "    step with byte_at_eq source pos", src.index("  unfold check.all_ascii_loop")
        )
        j = src.index("\n  next hge =>", i)
        return (
            src[:i]
            + """    dsimp only
    split
    next hin =>
"""
            + indent(src[i:j], "  ")
            + """
    next hout =>
      have h : (parser.specSrc source).length ≤ pos.val := by
        simp only [parser.specSrc, List.length_map]
        scalar_tac
      rw [WP.spec_ok, padded_ascii _ _ _ h]"""
            + src[j:]
        )
    if name == "CheckInt":
        i = src.index("theorem int_digits_step_eq")
        j = src.index("  unfold check.int_digits_step", i)
        k = src.index("    have hl : 0 + ", j)
        loop = src.index("theorem int_loop_aux", k)
        return (
            src[:i]
            + """theorem int_digits_skip (source : Slice U8) (tok : token.Token)
    (hne : tok.kind ≠ token.TokenKind.Number) :
    check.int_digits_step source tok = ok (.Ok ()) := by
  unfold check.int_digits_step
  cases h : tok.kind <;> simp
  exact False.elim (hne h)

"""
            + src[i:j]
            + """  by_cases hk' : tok.kind = token.TokenKind.Number
  · unfold check.int_digits_step
    simp only [hk', bind_ok, ↓reduceIte]
"""
            + src[k:loop].rstrip()
            + """
  · rw [int_digits_skip source tok hk', WP.spec_ok]
    apply CheckResult.ok
    simp [intTok, parser.specTok, hk']

"""
            + src[loop:]
        )
    if name == "CheckStream":
        i = src.index("  obtain ⟨d, hd, rfl⟩ := stream_inputs (kind_ne_Number t.kind)")
        j = src.index("  simp only [check.mixed_step", i)
        return (
            src[:i]
            + "  have hd := int_digits_skip source t hn\n"
            + src[j:].replace(
                "check.escape_token, check.int_digits_step,", "check.escape_token,", 1
            )
        )
    return src


REFERENCE = Path(__file__).resolve().parents[1] / "rattle/reference"
KEYWORD = re.compile(r"unfold statement.parse_(pass|break|continue)_stmt")


def rewrite(name, text):
    text = text.replace("import SeedbedPython.Funs", "import Runtime")
    if name == "Proofs.Parser.MemoRow":
        start = text.index("  unfold action.widen")
        end = text.index("def decodeSlot", start)
        proof = "  simp only [action.widen, WP.spec_ok, U32.cast_Usize_val_eq]\n\n"
        text = text[:start] + proof + text[end:]
    if name in ("Proofs.Keywords", "Proofs.Lexical.Keywords"):
        text = text.replace(
            "  unfold keyword\n",
            "  unfold keyword\n"
            "  simp only [show ¬ start > e by scalar_tac, show ¬ e > source.len by scalar_tac, ↓reduceIte]\n",
        )
    if name == "Proofs.Encoding":
        text = text.replace(
            "    step with ascii_valid_spec byte valid as ⟨v, hv⟩",
            """    let v := (valid && (byte != 0#u8)) && (byte < 128#u8)
    have hv : v = true ↔ valid = true ∧ byte.val ≠ 0 ∧ byte.val < 128 := by
      simp only [v, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_assoc]
      scalar_tac""",
        )
        text = text.replace(
            "  unfold ascii_block\n",
            "  unfold ascii_block\n  simp only [show ¬ pos > source.len by scalar_tac, ↓reduceIte]\n",
        )
    if name.startswith("Proofs.Check"):
        text = renames(adapt(name.split(".")[-1], text))
    if KEYWORD.search(text):
        text = "import Proofs.Parser.KeywordStep\n" + text
        text = KEYWORD.sub(r"rw [runtime_\1]\n  unfold keywordRule", text)
    if name == "Proofs.Parser.Pass":
        text = text.replace("subst r1_post\n        exact ha", "subst miss_post\n        exact ha")
        text = text.replace("subst r1_post\n        have hb", "subst err_post\n        have hb")
    return text


def sources(modules):
    result = {name: rewrite(name, text) for name, text in modules.items()}
    for name in ("Runtime", "Proofs.Parser.KeywordStep"):
        result[name] = (REFERENCE / (name.split(".")[-1] + ".lean")).read_text()
    return result
