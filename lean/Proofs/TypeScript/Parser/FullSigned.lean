import Proofs.TypeScript.Parser.FullSignedTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.signed

open Spec.TypeScript

private def required (readonly : Bool) : token.TokenKind :=
  if readonly then .KwReadonly else .Question

private theorem required_eq (readonly : Bool) :
    (if readonly then ok token.TokenKind.KwReadonly else ok token.TokenKind.Question) =
      ok (required readonly) := by
  cases readonly <;> rfl

private theorem required_kind (readonly : Bool) :
    specTokenKind (required readonly) = Full.modifierRequired readonly := by
  cases readonly <;> rfl

private theorem modifier_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (readonly : Bool)
    (answer : Initial.Reply Full.Node) (hz : q.depth.val = 0 → answer = .fail .exhausted)
    (hp : ∀ d, q.depth.val = d + 1 →
      answer = Full.Read.modifierReply src.spec ctx q.pos.val readonly) :
    modifier src s q readonly ⦃ r out => full.AtPost (specSource src.src) s r out answer ⦄ := by
  unfold modifier
  split
  next =>
    rw [WP.spec_ok]
    exact ⟨.refl h, hz (by scalar_tac)⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hp d hd, Full.Read.modifierReply, hm, hc]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      rw [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok x =>
      have hb := reader.scanned_bounds (x := x) hi.symm
      simp only [required_eq, kind_eq, Std.bind_ok, decide_eq_true_eq, specScan, required_kind,
        show specTokenKind .Plus = .plus by rfl, show specTokenKind .Minus = .minus by rfl,
        show specTokenKind x.kind = (specToken x).kind by rfl]
      by_cases hk : (specToken x).kind = Full.modifierRequired readonly
      · simp only [ite_eq_left hk]
        cases readonly
        · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, Std.bind_ok]
          refine record_at_spec (x := x) h h32 ?_ rfl
          erw [full.decodeNode, ite_eq_left hb]; rfl
        · simp only [Bool.true_and, ↓reduceIte, type_word.invalid_escape_eq, Std.bind_ok]
          by_cases he : (!ctx.flags.typeProbe &&
            ((specToken x).flags.fixed || (specToken x).flags.braced)) = true
          · simp only [ite_eq_left he, WP.spec_ok]
            exact ⟨.refl h, rfl⟩
          · simp only [ite_eq_right he]
            refine record_at_spec (x := x) h h32 ?_ rfl
            erw [full.decodeNode, ite_eq_left hb]; rfl
      simp only [ite_eq_right hk]
      by_cases hp : (specToken x).kind = .plus
      · simp only [ite_eq_left hp, ← required_kind]
        refine signed_tail_spec src s ctx x .PlusToken (required readonly) hm h h32
          q.pos.val (Full.modifierRule readonly) "plus" _ ?_ rfl (by cases readonly <;> decide)
        erw [full.decodeNode, ite_eq_left hb]; rfl
      simp only [ite_eq_right hp]
      by_cases hn : (specToken x).kind = .minus
      · simp only [ite_eq_left hn, ← required_kind]
        refine signed_tail_spec src s ctx x .MinusToken (required readonly) hm h h32
          q.pos.val (Full.modifierRule readonly) "minus" _ ?_ rfl (by cases readonly <;> decide)
        erw [full.decodeNode, ite_eq_left hb]; rfl
      · simp only [ite_eq_right hn, WP.spec_ok]
        exact ⟨.refl h, rfl, rfl⟩

theorem read_optional_modifier_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_optional_modifier src s q ⦃ r out => full.AtPost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .optional_modifier ctx q.pos.val) ⦄ := by
  apply modifier_spec src s q ctx hm hc h h32 false
  · intro hd
    rw [hd]; rfl
  · intro d hd
    rw [hd]
    exact Full.Read.run_optional_modifier d

theorem parse_optional_modifier_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_optional_modifier src s q ⦃ r out => full.AtPost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .optional_modifier ctx q.pos.val) ⦄ := by
  rw [parse_optional_modifier]
  simpa only [reader.Input.run_plain] using
    read_optional_modifier_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

theorem read_readonly_modifier_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_readonly_modifier src s q ⦃ r out => full.AtPost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .readonly_modifier ctx q.pos.val) ⦄ := by
  apply modifier_spec src s q ctx hm hc h h32 true
  · intro hd
    rw [hd]; rfl
  · intro d hd
    rw [hd]
    exact Full.Read.run_readonly_modifier d

theorem parse_readonly_modifier_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_readonly_modifier src s q ⦃ r out => full.AtPost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .readonly_modifier ctx q.pos.val) ⦄ := by
  rw [parse_readonly_modifier]
  simpa only [reader.Input.run_plain] using
    read_readonly_modifier_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.signed
