import Proofs.TypeScript.Lexical.TemplateDecode
import Proofs.TypeScript.Lexical.TemplateRead
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.scanner.template

open Spec.TypeScript

def TemplatePost (src : Slice U8) (r : core.result.Result (Option TemplateLiteral) error.LexError)
    (expected : TemplateLiteralResult) : Prop :=
  specLex (Option.map specLiteral) r = expected.map (Option.map summary) ∧
  ∀ actual t, r = .Ok (some actual) → expected = .ok (some t) →
    let span := specSpan actual.span
    let input := specSource src
    t.spans.flatMap (·.bytes input) = span.bytes input ∧
    (∃ start last : Usize, start.val = span.start + 1 ∧ last.val = span.stop - t.delimiter.bytes.length ∧
      Replays src last start (t.value input)) ∧
    ∀ before after, Covers input.length 0 span.start before →
      Covers input.length span.stop input.length after →
      (t.continuation = true → input[span.start]? = some 125 ∧ t.owns before after span.start) ∧
      (t.delimiter = .substitution →
        input[span.stop - 1]? = some 123 ∧ t.owns before after (span.stop - 1))

theorem TemplatePost.of_summary {src : Slice U8}
    {r : core.result.Result (Option TemplateLiteral) error.LexError}
    {expected : TemplateLiteralResult} {pos : Nat} {continuation tagged : Bool}
    (he : specLex (Option.map specLiteral) r = expected.map (Option.map summary))
    (hs : ∀ t, expected = .ok (some t) →
      templateLiteral (specSource src) pos continuation tagged = .ok (some t)) :
    TemplatePost src r expected := by
  refine ⟨he, ?_⟩
  rintro actual t rfl ht
  rw [ht] at he
  have eq : specLiteral actual = summary t := Option.some.inj (Except.ok.inj he)
  have hspan : specSpan actual.span = t.span := congrArg Prod.fst eq
  have h := hs t ht
  dsimp only
  rw [hspan]
  refine ⟨templateLiteral_bytes h, literal_replays h, ?_⟩
  obtain ⟨hp, hc, _⟩ := templateLiteral_some.mp h
  rw [hp, hc]
  exact fun _ _ hb ha => templateLiteral_braces h hb ha

theorem scan_template_literal_spec (src : Slice U8) (pos : Usize) (continuation tagged : Bool) :
    scan_template_literal src pos continuation tagged ⦃ r =>
      TemplatePost src r (templateLiteral (specSource src) pos.val continuation tagged) ⦄ := by
  apply WP.spec_mono (read_template_spec src pos continuation tagged)
  exact fun _ he => TemplatePost.of_summary he (fun _ h => h)

end seedbed_typescript.scanner.template
