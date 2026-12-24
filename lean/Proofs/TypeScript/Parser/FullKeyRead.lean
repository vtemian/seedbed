import Proofs.TypeScript.Parser.FullKeyName
import Proofs.TypeScript.Parser.FullKeyLiteral
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_keys

open Spec.TypeScript

theorem template_spec (src : Slice U8) (s : text.Span) :
    template src s ⦃ r => Valid src r
      ((replayTemplateLiteral (specSource src) (specSpan s)).map
        (TemplateLiteral.value (specSource src))) ⦄ := by
  let more := (specSource src)[s.start.val]? == some 125
  rw [template, continuation_eq, Std.bind_ok, replayTemplateLiteral]
  apply WP.spec_bind (scanner.template.scan_template_literal_spec src s.start more true)
  rintro r ⟨eq, replay⟩
  change _ ⦃ out => Valid src out
    ((match templateLiteral (specSource src) s.start.val more true with
      | .ok (some v) => if v.span = specSpan s then some v else none
      | _ => none).map (TemplateLiteral.value (specSource src))) ⦄
  cases hs : templateLiteral (specSource src) s.start.val more true with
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
      · have summary : scanner.template.specLiteral actual = scanner.template.summary literal :=
          Option.some.inj (Except.ok.inj eq)
        have span : specSpan actual.span = literal.span := congrArg Prod.fst summary
        have delim : scanner.template.specDelimiter actual.delimiter = literal.delimiter :=
          congrArg (·.2.2.1) summary
        obtain ⟨_, ⟨first, last, hf, hl, hr⟩, _⟩ := replay actual literal rfl hs
        simp only [same_span_eq, span, Std.bind_ok]
        by_cases hit : literal.span = specSpan s
        · simp only [hit, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [span, hit] at hf hl
          apply WP.spec_bind (width_eq actual.delimiter)
          intro count hc
          rw [delim] at hc
          change first.val = s.start.val + 1 at hf
          change last.val = s.stop.val - literal.delimiter.bytes.length at hl
          have steps := Steps.template hr
          have le := steps.base
          have max := first.hmax
          have ok : count.val ≤ s.stop.val := by
            by_contra tooBig
            rw [← hc, Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge tooBig))] at hl
            scalar_tac
          step as ⟨a, ha⟩
          step as ⟨b, hb⟩
          rw [show a = first by scalar_tac, show b = last by scalar_tac]
          exact (WP.spec_ok _).mpr (.some ⟨_, steps, rfl⟩)
        · simp only [hit, decide_false, Bool.not_false, ↓reduceIte]
          exact (WP.spec_ok _).mpr .none
      · contradiction

theorem raw_spec (src : Slice U8) (s : text.Span) :
    raw s ⦃ k => Key.Reads src k ((specSpan s).bytes (specSource src)) ⦄ := by
  rw [raw, WP.spec_ok]
  exact ⟨[], .done, (List.append_nil _).symm⟩

theorem read_spec (src : Slice U8) (s : text.Span) (how : Spelling) :
    read src s how ⦃ r => Valid src r
      (Full.SourceKey.value (specSource src) (specSpan s) how.view) ⦄ := by
  cases how with
  | Raw =>
    rw [read]
    apply WP.spec_bind (raw_spec src s)
    exact fun _ h => (WP.spec_ok _).mpr (.some h)
  | Scalar => exact scalar_spec src s.start s.stop
  | Identifier => exact identifier_spec src s.start s.stop
  | Quoted => exact quoted_spec src s
  | Template => exact template_spec src s
  | Private =>
    rw [read, Spelling.view]
    split
    · have h : (specSpan s).stop ≤ (specSpan s).start := by simp only [specSpan]; scalar_tac
      rw [Full.SourceKey.private_empty h]
      exact (WP.spec_ok _).mpr .none
    · step as ⟨start, hs⟩
      rw [Full.SourceKey.value]
      change _ ⦃ r => Valid src r
        (replayName (specSource src) (s.start.val + 1) s.stop.val) ⦄
      rw [← hs]
      exact scalar_spec src start s.stop

end seedbed_typescript.parser.full.check_keys
