import Proofs.Parser.PatValue
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def gpAlt : Spec.Peg Spec.Rule := .seq [.tok .Lpar, .ref .pattern, .tok .Rpar]

def gpBody : RuleFn := fun source state pos val => do
  let b ← parser.«at» state pos token.TokenKind.Lpar
  if b then
    let i ← pos + 1#usize
    let (r1, state1) ← pattern.parse_pattern source state i val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none =>
        let r2 ← no_match tree.NodeId
        ok (r2, state1)
      | some inner =>
        let b1 ← parser.«at» state1 inner.«end» token.TokenKind.Rpar
        if b1 then
          let i1 ← inner.«end» + 1#usize
          let r2 ← parser.matched inner.value i1
          ok (r2, state1)
        else
          let r2 ← no_match tree.NodeId
          ok (r2, state1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else
    let r1 ← no_match tree.NodeId
    ok (r1, state)

theorem parse_group_pattern_eq : pattern.parse_group_pattern = viaDescend gpBody := by
  funext src s pos x
  unfold pattern.parse_group_pattern viaDescend gpBody
  rfl

section
variable (st : Spec.Stubs)

theorem gp_body : (Spec.grammar st).body .group_pattern = .choice ([] ++ [gpAlt]) := rfl

theorem gp_leftRec : (Spec.grammar st).leftRec .group_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem gp_action (src : List Nat) (toks : List Spec.Tok) (p q a b : Nat) (v : Spec.Node) :
    (Spec.grammar st).action src toks .group_pattern p q (.alt 0 (.seq [.tok a, .val (.node v), .tok b])) =
      .node v := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.groupPatternAction]

variable (src : List Nat) (toks : List Spec.Tok)

theorem grp_first (n p : Nat) (hk : Spec.kindAt toks p = some .Lpar) :
    cx st src toks p n gpAlt =
      (Spec.run (Spec.grammar st) src toks n [] (p + 1) .pattern).bind
        (kont st src toks n [.tok .Rpar] [.tok p]) := by
  show SQ st src toks n [.tok .Lpar, .ref .pattern, .tok .Rpar] [] p = _
  rw [SQ_tok]
  simp only [hk, ↓reduceIte, List.nil_append]
  rw [SQ_ref]

theorem grp_no (n p : Nat) (hk : Spec.kindAt toks p ≠ some .Lpar) :
    cx st src toks p n gpAlt = some .fail := by
  show SQ st src toks n [.tok .Lpar, .ref .pattern, .tok .Rpar] [] p = _
  rw [SQ_tok]
  simp [hk]

theorem grp_second (n p q : Nat) (v1 : Spec.Node) (hk : Spec.kindAt toks q = some .Rpar) :
    kont st src toks n [.tok .Rpar] [.tok p] (resOf (.matched (.node v1) q)) =
      some (.ok (.seq [.tok p, .val (.node v1), .tok q]) (q + 1)) := by
  simp [kont, resOf, SQ_tok, hk, SQ_nil]

theorem grp_second_no (n p q : Nat) (v1 : Spec.Node) (hk : Spec.kindAt toks q ≠ some .Rpar) :
    kont st src toks n [.tok .Rpar] [.tok p] (resOf (.matched (.node v1) q)) = some .fail := by
  simp [kont, resOf, SQ_tok, hk]

end

theorem gp_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .group_pattern seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src .pattern pattern.parse_pattern x) :
    AltSpec st toks src seeds pos gpBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n gpAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .group_pattern pos.val nodes
        (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold gpBody
  step with at_kind_spec s pos .Lpar (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨b0, hb0⟩
  split
  · rename_i hb0t
    obtain ⟨hlt, hkk⟩ := hb0.mp hb0t
    have hk' := kindAt_of_at toks s pos.val .Lpar ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n gpAlt) = fun n =>
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1) .pattern).bind
          (kont st (specSrc src) (specToks toks) n [.tok .Rpar] [.tok pos.val]) := by
      funext n
      exact grp_first st _ _ n pos.val hk'
    rw [hF]
    step with hT seeds s i he (SeedsFit.later hfit (by rw [hi']; scalar_tac)) hg
      (by rw [hi']; exact hnext) hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hi'] at g6
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err err =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨g1, g2, trivial, trivial, trivial, pe_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none st toks src _ _ _ _ g6⟩
      | some inner =>
        simp only []
        obtain ⟨v1, hsa1, hmv1⟩ := g6
        obtain ⟨h31, h32, h33⟩ := g3
        step with at_kind_spec s1 inner.«end» .Rpar
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hb1t
          obtain ⟨hlt1, hk1⟩ := hb1.mp hb1t
          have hk1' := kindAt_of_at toks s1 inner.«end».val .Rpar g1.1 hlt1 hk1
          have hkt : (toks.val[inner.«end».val]'(by rw [← g1.1]; exact hlt1)).kind = .Rpar := by
            have e := g1.1; subst e; exact hk1
          step as ⟨i1, hi1⟩
          have hi1' : i1.val = inner.«end».val + 1 := hi1
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (some _)›
          have hlt1' : inner.«end».val < toks.val.length := by rw [← g1.1]; exact hlt1
          refine ⟨g1, g2, ⟨by scalar_tac, by scalar_tac, h33⟩,
            ⟨by scalar_tac, by scalar_tac, ?_⟩, ⟨g5, g7⟩, .seq [.tok pos.val, .val (.node v1), .tok inner.«end».val],
            eventually_bind (ev_run hsa1) (eventually_const (fun n => by
              rw [hi1']
              exact grp_second st _ _ n pos.val inner.«end».val v1 hk1')),
            v1, ?_, hmv1⟩
          · have hpe : i1.val - 1 = inner.«end».val := by scalar_tac
            simp only [hpe, hkt]
            simp [Spec.isLayoutKind]
          · rw [hi1']
            exact gp_action st _ _ _ _ _ _ _
        · rename_i hb1t
          have hk1' := kindAt_of_not_at toks s1 inner.«end».val .Rpar g1.1 (fun h => hb1t (hb1.mpr h))
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
            eventually_bind (ev_run hsa1) (eventually_const (fun n => by
              rw [grp_second_no st _ _ n pos.val _ v1 hk1']))⟩
  · rename_i hb0t
    have hk' := kindAt_of_not_at toks s pos.val .Lpar ht (fun h => hb0t (hb0.mpr h))
    step*
    subst_vars
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
      eventually_const (fun n => grp_no st _ _ n pos.val hk')⟩

theorem gp_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hT : RuleSpec st toks src .pattern pattern.parse_pattern x) :
    RawSpec st toks src .group_pattern gpBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .group_pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (gp_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hT))
  rw [chain_run st _ _ .group_pattern pos.val [] gpAlt (gp_leftRec st) (gp_body st) n]
  rfl

theorem parse_group_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hT : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .pattern pattern.parse_pattern c) :
    RuleSpec st toks src .group_pattern pattern.parse_group_pattern b := by
  rw [parse_group_pattern_eq]
  exact desc_rule_step st toks src .group_pattern gpBody b
    (fun c hc => gp_raw_step st toks src c (hT c hc))

end seedbed_python.parser
