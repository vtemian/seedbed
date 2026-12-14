import Proofs.Parser.SingleTargetSub
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def parenGen (fN : RuleFn) : RuleFn := fun source state pos budget => do
  let b ← parser.«at» state pos token.TokenKind.Lpar
  if b
  then
    let i ← pos + 1#usize
    let (r, state1) ← fN source state i budget
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | none =>
        let r1 ← no_match tree.NodeId
        ok (r1, state1)
      | some inner =>
        let b1 ← parser.«at» state1 inner.«end» token.TokenKind.Rpar
        if b1
        then
          let i1 ← inner.«end» + 1#usize
          let r1 ← parser.matched inner.value i1
          ok (r1, state1)
        else
          let r1 ← no_match tree.NodeId
          ok (r1, state1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r1, state1)
  else
    let r ← no_match tree.NodeId
    ok (r, state)

theorem paren_gen_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R N : Spec.Rule) (idx : Nat) (fN : RuleFn)
    (hact : ∀ p q a b (v : Spec.Node), (Spec.grammar st).action (specSrc src) (specToks toks) R p q
      (.alt idx (.seq [.tok a, .val (.node v), .tok b])) = .node v)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit R seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src N fN x) :
    AltSpec st toks src seeds pos (parenGen fN) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.tok .Lpar, .ref N, .tok .Rpar])) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt idx t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold parenGen
  step with at_kind_spec s pos .Lpar (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Lpar ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.tok .Lpar, .ref N, .tok .Rpar])) = fun n =>
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1) N).bind
          (kont st (specSrc src) (specToks toks) n [.tok .Rpar] [.tok pos.val]) := by
      funext n
      show SQ st _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte]
      rw [SQ_ref]
      rfl
    rw [hF]
    step with hT seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext) hml hm hms
      as ⟨r1, s1, h1⟩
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
        exact ⟨g1, g2, trivial, trivial, trivial, ln_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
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
        obtain ⟨v, hsa, hmv⟩ := g6
        step with at_kind_spec s1 inner.«end» .Rpar
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hbb1
          obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
          have hk1' := kindAt_of_at toks s1 inner.«end».val .Rpar g1.1 hlt1 hk1
          have hlt1' : inner.«end».val < toks.val.length := by rw [← g1.1]; exact hlt1
          have hkt : (toks.val[inner.«end».val]'(by rw [← g1.1]; exact hlt1)).kind = .Rpar := by
            have := g1.1
            subst this
            exact hk1
          step as ⟨i1, hi1⟩
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (some (⟨inner.value, i1⟩ : Hit tree.NodeId))›
          have e1 : pos.val ≤ i1.val := by have := g3.1; scalar_tac
          have e2 : i1.val ≤ toks.val.length := by scalar_tac
          have e3 : 0 < i1.val := by scalar_tac
          have e4 : i1.val - 1 < toks.val.length := by scalar_tac
          refine ⟨g1, g2, ⟨e1, e2, g3.2.2⟩, ⟨e3, e4, ?_⟩, ⟨g5, g7⟩,
            .seq [.tok pos.val, .val (.node v), .tok inner.«end».val], ?_,
            ⟨v, hact _ _ _ _ v, hmv⟩⟩
          · have hpe : i1.val - 1 = inner.«end».val := by scalar_tac
            simp only [hpe, hkt, Spec.isLayoutKind]
          · exact ln_yes st toks src _ _ _ v _ _ _ hsa (fun n => by
              simp [SQ_tok, hk1', SQ_nil, hi1])
        · rename_i hbb1
          have hk1' := kindAt_of_not_at toks s1 inner.«end».val .Rpar g1.1 (fun h => hbb1 (hb1.mpr h))
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, ln_yes st toks src _ _ _ v _ _ _ hsa (fun n => by
            simp [SQ_tok, hk1'])⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Lpar ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, Spec.exec, Spec.execSeq, hk'])⟩

end seedbed_python.parser
