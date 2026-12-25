import Proofs.TypeScript.Parser.FullTypeWord
import Spec.TypeScript.Full.ReadExportNamespaceRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.export_namespace

open Spec.TypeScript

def KeywordPost (r : core.result.Result token.Token error.ParseError)
    (answer : Initial.Reply Token) : Prop :=
  match r with
  | .Err e => ∃ reason, answer = .fail reason ∧
      ∀ s : full.Parser, full.FailurePost (B := Full.Node) s s e (.fail reason)
  | .Ok x => answer = .hit (specToken x) x.span.stop.val { tokens := [specToken x] }

theorem export_keyword_spec (src : reader.Input) [src.Fresh] (mode : token.Mode) (q : full.Request)
    (k : token.TokenKind) (required : Bool) (ctx : Initial.Context)
    (hm : ctx.mode = specMode mode) (hc : q.context = full.project ctx) :
    export_keyword src mode q k required ⦃ r => KeywordPost r
      (Full.Read.exportKeywordReply src.spec ctx q.pos.val (specTokenKind k) required) ⦄ := by
  unfold export_keyword
  step as ⟨item, hi⟩
  simp only [specGoal, Full.Read.scan] at hi
  rw [Full.Read.exportKeywordReply, hm, ← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.lexical (specLexError e), rfl, fun _ => rfl⟩
  | Ok x =>
    simp only [specScan, hc, kind_ne, type_word.invalid_escape_eq, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    by_cases hk : specTokenKind x.kind = specTokenKind k
    · simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
      by_cases he : (!ctx.flags.typeProbe &&
          ((specToken x).flags.fixed || (specToken x).flags.braced)) = true
      · simp only [ite_eq_left he, WP.spec_ok]
        exact ⟨.syntaxError x.span.start.val, rfl, fun _ => rfl⟩
      · simp only [ite_eq_right he, WP.spec_ok]
        rfl
    simp only [ite_eq_right hk, ↓reduceIte]
    cases required <;> simp
    · exact ⟨.miss, rfl, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨.syntaxError x.span.start.val, rfl, fun _ => rfl⟩

def HeadPost (log : trace.Trace) (kw marker ns : token.Token)
    (r : core.result.Result Unit error.ParseError) (out : trace.Trace) : Prop :=
  (r = .Err .TooLarge ∧ out.Valid ∧ log.entries <+: out.entries ∧ Usize.max ≤ out.slots.val.length) ∨
  (r = .Ok () ∧ out.Valid ∧ out.entries = log.entries ++ [trace.blank kw, trace.blank marker, trace.blank ns])

theorem push_head_spec (log : trace.Trace) (kw marker ns : token.Token) (h : log.Valid) :
    push_head log kw marker ns ⦃ r out => HeadPost log kw marker ns r out ⦄ := by
  unfold push_head
  step with trace.Trace.push_entries log kw h as ⟨r, first, hf⟩
  rcases hf with ⟨rfl, heq, hmax⟩ | ⟨rfl, h₁, _, ht₁⟩
  · subst first
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact Or.inl ⟨rfl, h, by simp, hmax ▸ (show log.live.val ≤ log.slots.val.length from h)⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  step with trace.Trace.push_entries first marker h₁ as ⟨r, second, hs⟩
  rcases hs with ⟨rfl, heq, hmax⟩ | ⟨rfl, h₂, _, ht₂⟩
  · subst second
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact Or.inl ⟨rfl, h₁, ⟨[trace.blank kw], ht₁.symm⟩,
      hmax ▸ (show first.live.val ≤ first.slots.val.length from h₁)⟩
  simp only [Std.bind_ok]
  apply WP.spec_mono (trace.Trace.push_entries second ns h₂)
  rintro ⟨r, out⟩ (⟨rfl, heq, hmax⟩ | ⟨rfl, h₃, _, ht₃⟩)
  · subst out
    exact Or.inl ⟨rfl, h₂, ⟨[trace.blank kw, trace.blank marker], by simp [ht₂, ht₁]⟩,
      hmax ▸ (show second.live.val ≤ second.slots.val.length from h₂)⟩
  · exact Or.inr ⟨rfl, h₃, by simp [ht₃, ht₂, ht₁]⟩

end seedbed_typescript.parser.export_namespace
