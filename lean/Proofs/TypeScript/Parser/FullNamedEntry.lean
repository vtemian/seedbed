import Proofs.TypeScript.Parser.ParserLogical
import Proofs.TypeScript.Parser.FullSpecifier
import Spec.TypeScript.Full.ReadNamedEntryRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.named_list

open Spec.TypeScript

theorem from_string_spec (src : reader.Input) (pos : Usize) (mode : token.Mode) :
    from_string src pos mode ⦃ r => r = Full.Read.fromString src.spec pos.val (specMode mode) ⦄ := by
  unfold from_string Full.Read.fromString
  step as ⟨first, hs⟩
  simp only [specGoal, Full.Read.scan] at hs
  rw [← hs]
  cases first with
  | Err => simp [specScan]
  | Ok x =>
    simp only [specScan, kind_ne, Std.bind_ok, show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .KwFrom = .kwFrom by rfl]
    by_cases hk : specTokenKind x.kind = .kwFrom
    case neg => simp only [ite_eq_right hk, ↓reduceIte, WP.spec_ok]
    simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
    step as ⟨second, ht⟩
    simp only [specGoal, Full.Read.scan] at ht
    rw [show (specToken x).span.stop = x.span.stop.val by rfl, ← ht]
    cases second with
    | Err => simp [specScan]
    | Ok y =>
      simp only [specScan, kind_eq, WP.spec_ok, show (specToken y).kind = specTokenKind y.kind by rfl,
        show specTokenKind .StringLiteral = .stringLiteral by rfl]
      apply Bool.eq_iff_iff.mpr
      simp

theorem named_entry_spec (src : reader.Input) (s : full.Parser) (q : full.Request)
    (importing : Bool) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    named_entry src s q importing ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.namedEntryReply src.spec ctx q.pos.val q.depth.val importing) ⦄ := by
  unfold named_entry Full.Read.namedEntryReply
  step with from_string_spec src q.pos s.mode as ⟨found, hf⟩
  rw [hm, ← hf]
  cases found
  · cases importing <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact specifier.read_export_specifier_spec src s q ctx hm hc h h32
    · exact specifier.read_import_specifier_spec src s q ctx hm hc h h32
  · simp only [↓reduceIte, WP.spec_ok]
    exact ⟨.refl h, rfl, rfl⟩

def CommaRel (_ : full.Parser) (p : Usize) (v stop : Nat) : Prop := v = p.val ∧ stop = p.val

theorem read_named_comma_spec (src : reader.Input) (s : full.Parser) (pos : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (h : s.log.Valid) :
    read_named_comma src s pos ⦃ r out => full.Post CommaRel s r out
      (Full.Read.namedCommaReply src.spec ctx pos.val) ⦄ := by
  unfold read_named_comma Full.Read.namedCommaReply Full.Read.namedCommaToken
  step as ⟨item, hi⟩
  simp only [specGoal, Full.Read.scan] at hi
  rw [hm, ← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok comma =>
    simp only [kind_ne, Std.bind_ok, specScan,
      show (specToken comma).kind = specTokenKind comma.kind by rfl,
      show specTokenKind .Comma = .comma by rfl]
    by_cases hc : specTokenKind comma.kind = .comma
    case neg =>
      simp only [ite_eq_right hc, ↓reduceIte, WP.spec_ok]
      exact ⟨.refl h, rfl, rfl⟩
    simp only [ite_eq_left hc, Bool.false_eq_true, ↓reduceIte]
    step with trace.Trace.trace_push_spec s.log comma h as ⟨r, log, hl⟩
    rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      exact ⟨full.Extends.append_log (s := s) hv ht, _, _, _, rfl, ⟨rfl, rfl⟩, by simp [ht]⟩

theorem named_comma_spec (src : Slice U8) (s : full.Parser) (pos : Usize)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (h : s.log.Valid) :
    named_comma src s pos ⦃ r out => full.Post CommaRel s r out
      (Full.namedCommaReply (specSource src) ctx pos.val) ⦄ := by
  rw [named_comma]
  simpa only [reader.Input.spec, Option.map_none, Full.Read.namedCommaReply_none] using
    read_named_comma_spec ⟨src, none⟩ s pos ctx hm h

end seedbed_typescript.parser.named_list
