import Proofs.TypeScript.Parser.FullModifierFollow
import Proofs.TypeScript.Parser.FullTypeWord
import Spec.TypeScript.Full.ModifierRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.modifier

open Spec.TypeScript

theorem modifier_kind_eq (k : token.TokenKind) :
    modifier_kind k = ok (Full.modifierSelect (specTokenKind k)).isSome := by
  cases k <;> rfl

theorem parse_modifier_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_modifier src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .modifier ctx q.pos.val) ⦄ := by
  unfold parse_modifier
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.run_modifier, Full.modifierWordReply, hm, hc]
    step as ⟨item, hi⟩
    simp only [specGoal] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      have hb := primary.scanned_bounds (x := x) hi.symm
      have hx : (specToken x).kind = specTokenKind x.kind := rfl
      simp only [specScan, hx, modifier_kind_eq, Std.bind_ok]
      cases hs : Full.modifierSelect (specTokenKind x.kind) with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩
      | some entry =>
        simp only [Option.isSome_some, ↓reduceIte, Full.Leaf.modifierResult, hx,
          show (specToken x).span.stop = x.span.stop.val by rfl,
          modifier_follows_eq src x.span.stop s.mode ctx x.kind hm,
          type_word.invalid_escape_eq, Std.bind_ok]
        by_cases hf : Full.modifierAhead (specSource src) ctx x.span.stop.val (specTokenKind x.kind) = true
        case neg =>
          simp only [ite_eq_right hf, WP.spec_ok]
          exact ⟨.refl h, rfl, rfl⟩
        simp only [ite_eq_left hf]
        by_cases he : (!ctx.flags.typeProbe &&
          ((specToken x).flags.fixed || (specToken x).flags.braced)) = true
        · simp only [ite_eq_left he, WP.spec_ok]
          exact ⟨.refl h, rfl⟩
        · simp only [ite_eq_right he]
          refine primary.record_spec (v := .inContext ctx (specSpan x.span)
            entry.kind (entry.fields (specToken x))) h h32 ?_ rfl
          rw [full.decodeNode, ite_eq_left hb]
          exact Full.modifierSelect_node hs (specToken x) (full.fullFlags (full.project ctx))

end seedbed_typescript.parser.modifier
