import Proofs.TypeScript.Parser.FullKeyStream
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_keys

open Spec.TypeScript

theorem same_span_eq (a b : text.Span) :
    same_span a b = ok (decide (specSpan a = specSpan b)) := by
  by_cases first : a.start = b.start
  · have eq : a.start.val = b.start.val := by rw [first]
    simp [same_span, specSpan, first, eq, UScalar.eq_equiv]
  · have ne : a.start.val ≠ b.start.val := by scalar_tac
    simp [same_span, specSpan, first, ne, UScalar.eq_equiv]

theorem quoted_spec (src : Slice U8) (s : text.Span) :
    quoted src s ⦃ r => Valid src r
      ((replayStringLiteral (specSource src) (specSpan s)).map StringLiteral.value) ⦄ := by
  rw [quoted, replayStringLiteral]
  apply WP.spec_bind (scanner.string.scan_string_literal_spec src s.start)
  rintro r ⟨eq, replay⟩
  change _ ⦃ out => Valid src out
    ((match stringLiteral (specSource src) s.start.val with
      | .ok (some v) => if v.span = specSpan s then some v else none
      | _ => none).map StringLiteral.value) ⦄
  cases hs : stringLiteral (specSource src) s.start.val with
  | error =>
    rw [hs] at eq
    cases r <;> first | contradiction | exact (WP.spec_ok _).mpr .none
  | ok x =>
    rw [hs] at eq
    cases x with
    | none =>
      rcases r with (_ | ⟨actual⟩) | err
      · exact (WP.spec_ok _).mpr .none
      · cases Except.ok.inj eq
      · contradiction
    | some literal =>
      rcases r with (_ | ⟨actual⟩) | err
      · cases Except.ok.inj eq
      · have summary : scanner.string.specLiteral actual = scanner.string.summary literal :=
          Option.some.inj (Except.ok.inj eq)
        have span : specSpan actual.span = literal.span := congrArg Prod.fst summary
        obtain ⟨_, first, last, hf, hl, hr⟩ := replay actual literal rfl hs
        simp only [same_span_eq, span, Std.bind_ok]
        by_cases hit : literal.span = specSpan s
        · simp only [hit, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have bounds := span.trans hit
          simp only [specSpan, Span.mk.injEq] at bounds
          have max := first.hmax
          step as ⟨a, ha⟩
          step as ⟨b, hb⟩
          rw [show a = first by scalar_tac, show b = last by scalar_tac]
          exact (WP.spec_ok _).mpr (.some ⟨_, Steps.quoted hr, rfl⟩)
        · simp only [hit, decide_false, Bool.not_false, ↓reduceIte]
          exact (WP.spec_ok _).mpr .none
      · contradiction

theorem continuation_eq (src : Slice U8) (pos : Usize) :
    continuation src pos = ok ((specSource src)[pos.val]? == some 125) := by
  obtain ⟨b, hr, hb⟩ := parser.file.result_of_spec (source.read_byte_spec src pos)
  rw [continuation, hr, Std.bind_ok]
  unfold readByte at hb
  cases h : (specSource src)[pos.val]? <;> rw [h] at hb
  · cases b <;> first | contradiction | rfl
  · cases b with
    | none => contradiction
    | some v =>
      have byte : v.value.val = _ := congrArg ByteStep.value (Option.some.inj hb)
      simp [← byte, UScalar.eq_equiv]

theorem width_eq (d : scanner.template.TemplateDelimiter) :
    width d ⦃ n => n.val = (scanner.template.specDelimiter d).bytes.length ⦄ := by
  cases d <;> exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.parser.full.check_keys
