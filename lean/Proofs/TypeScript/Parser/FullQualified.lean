import Proofs.TypeScript.Parser.FullQualifiedProperty
import Proofs.TypeScript.Parser.FullSegment
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.qualified

open Spec.TypeScript

theorem read_qualified_name_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_qualified_name src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .qualified_name ctx q.pos.val) ⦄ := by
  unfold read_qualified_name
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_qualified_name, Full.Read.qualifiedNameReply, hm]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      simp only [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok dot =>
      simp only [kind_ne, Std.bind_ok, specScan,
        show (specToken dot).kind = specTokenKind dot.kind by rfl,
        show specTokenKind .Dot = .dot by rfl]
      by_cases hk : specTokenKind dot.kind = .dot
      case neg =>
        simp only [ite_eq_right hk, ↓reduceIte, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩
      simp only [ite_eq_left hk, Bool.false_eq_true, ↓reduceIte]
      step as ⟨peek, hn⟩
      simp only [specGoal, Full.Read.scan] at hn
      rw [show (specToken dot).span.stop = dot.span.stop.val by rfl, ← hn]
      cases peek with
      | Err e =>
        rw [WP.spec_ok]
        exact ⟨.refl h, rfl⟩
      | Ok x =>
        simp only [kind_eq, Std.bind_ok, specScan, decide_eq_true_eq,
          show (specToken x).kind = specTokenKind x.kind by rfl,
          show specTokenKind .Less = .less by rfl]
        by_cases ht : specTokenKind x.kind = .less
        · simp only [ite_eq_left ht, WP.spec_ok]
          exact ⟨.refl h, rfl, rfl⟩
        simp only [ite_eq_right ht]
        step as ⟨i, hi⟩
        have eq : d = i.val := by scalar_tac
        rw [eq]
        step with trace.Trace.push_entries s.log dot h as ⟨r, l, hl⟩
        rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, tokens⟩
        · simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        apply WP.spec_mono (qualified_property_spec src { s with log := l }
          { q with pos := dot.span.stop, depth := i } ctx x hm hc hv h32 (by rw [hm]; exact hn.symm))
        rintro ⟨_, _⟩ post
        exact named.segment_post .qualified_name q.pos.val hv tokens
          (Full.qualifiedProperty_committed _ _) post

theorem parse_qualified_name_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_qualified_name src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .qualified_name ctx q.pos.val) ⦄ := by
  rw [parse_qualified_name]
  simpa only [reader.Input.run_plain] using
    read_qualified_name_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.qualified
