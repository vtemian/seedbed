import Proofs.Parser.Atom
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def groupInner : RuleFn :=
  refChain (.yield_expr, expression.parse_yield_expr) [(.named_expression, expression.parse_named_expression)]

def groupBody : RuleFn := fun src s pos x => do
  let b ← parser.«at» s pos token.TokenKind.Lpar
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← groupInner src s i x
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none =>
        let r2 ← no_match tree.NodeId
        ok (r2, state1)
      | some inner =>
        let b1 ← parser.«at» state1 inner.«end» token.TokenKind.Rpar
        if b1
        then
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
    ok (r1, s)

theorem parse_group_eq : expression.parse_group = viaDescend groupBody := by
  funext src s pos x
  unfold expression.parse_group viaDescend groupBody groupInner refChain orElse expression.group_inner
  rfl

def grpAlt : Spec.Peg Spec.Rule :=
  .seq [.tok .Lpar, .choice [.ref .yield_expr, .ref .named_expression], .tok .Rpar]

theorem group_body (st : Spec.Stubs) : (Spec.grammar st).body .group = .choice ([] ++ [grpAlt]) := rfl

theorem group_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .group = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem group_action (st : Spec.Stubs) (toks : List Spec.Tok) (p q a b j : Nat) (v : Spec.Node) :
    (Spec.grammar st).action src toks .group p q (.alt 0 (.seq [.tok a, .alt j (.val (.node v)), .tok b])) =
      .node v := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.groupAction]

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem SQ_gen (n : Nat) (e : Spec.Peg Spec.Rule) (hc : e.isCut = false) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ st src toks n (e :: rest) acc p =
      (Spec.exec src toks (Spec.run (Spec.grammar st) src toks n []) [] e p).bind (kont st src toks n rest acc) := by
  simp only [SQ, Spec.execSeq]
  congr 1
  funext res
  cases res <;> simp [kont, SQ, hc]

end

theorem group_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .group seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hY : RuleSpec st toks src .yield_expr expression.parse_yield_expr x)
    (hN : RuleSpec st toks src .named_expression expression.parse_named_expression x) :
    AltSpec st toks src seeds pos groupBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n grpAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .group pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold groupBody
  step with at_kind_spec s pos .Lpar (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Lpar ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n grpAlt) = fun n =>
        (Spec.execChoice (specSrc src) (specToks toks)
          (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) []
          ([(Spec.Rule.yield_expr, expression.parse_yield_expr),
            (Spec.Rule.named_expression, expression.parse_named_expression)].map
              (fun y => Spec.Peg.ref y.1)) 0 (pos.val + 1)).bind
          (kont st (specSrc src) (specToks toks) n [.tok .Rpar] [.tok pos.val]) := by
      funext n
      show SQ st _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte]
      rw [SQ_gen st _ _ n _ rfl]
      rfl
    have hinner := refChain_spec st toks src seeds i x f hf he (by rw [hi]; exact hnext)
      [(.named_expression, expression.parse_named_expression)] (.yield_expr, expression.parse_yield_expr) 0
      (fun y hy => by
        simp at hy
        rcases hy with rfl | rfl <;> exact SeedsFit.later hfit (by rw [hi]; scalar_tac))
      (fun y hy => by
        simp at hy
        rcases hy with rfl | rfl
        exacts [hY, hN])
    rw [hF]
    unfold groupInner
    step with hinner s hg hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1
    rw [hi] at g6
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err err =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        subst_vars
        exact ⟨g1, g2, trivial, trivial, trivial,
          agree_exit (fun _ => rfl) (fun _ => rfl) g6 (by simp [resErr])⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, g5, agree_exit (fun _ => rfl) (fun _ => rfl) g6 (by simp)⟩
      | some inner =>
        simp only []
        obtain ⟨t, hev, j, v, rfl, hmv⟩ := g6
        step with at_kind_spec s1 inner.«end» .Rpar
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hbb1
          obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
          have hk1' := kindAt_of_at toks s1 inner.«end».val .Rpar g1.1 hlt1 hk1
          have hlt1' : inner.«end».val < toks.val.length := by rw [← g1.1]; exact hlt1
          have hkt : (toks.val[inner.«end».val]).kind = .Rpar := by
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
          refine ⟨g1, g2, ⟨e1, e2, g3.2.2⟩, ⟨e3, e4, ?_⟩, g5,
            .seq [.tok pos.val, .alt j (.val (.node v)), .tok inner.«end».val], ?_,
            ⟨v, group_action st _ _ _ _ _ _ _, hmv⟩⟩
          · have hpe : i1.val - 1 = inner.«end».val := by scalar_tac
            simp only [hpe, hkt, Spec.isLayoutKind]
          · exact eventually_bind hev (eventually_const (fun n => by
              simp [kont, SQ_tok, hk1', SQ_nil, hi1]))
        · rename_i hbb1
          have hk1' := kindAt_of_not_at toks s1 inner.«end».val .Rpar g1.1 (fun h => hbb1 (hb1.mpr h))
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, g5, eventually_bind hev (eventually_const (fun n => by
            simp [kont, SQ_tok, hk1']))⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Lpar ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, grpAlt, Spec.exec, Spec.execSeq, hk'])⟩

theorem group_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (x : Usize)
    (hY : RuleSpec st toks src .yield_expr expression.parse_yield_expr x)
    (hN : RuleSpec st toks src .named_expression expression.parse_named_expression x) :
    RawSpec st toks src .group groupBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .group _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (group_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hY hN))
  rw [chain_run st _ _ .group pos.val [] grpAlt (group_not_leftRec st) (group_body st) n]
  rfl

theorem parse_group_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hY : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .yield_expr expression.parse_yield_expr c)
    (hN : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .named_expression expression.parse_named_expression c) :
    RuleSpec st toks src .group expression.parse_group b := by
  rw [parse_group_eq]
  exact desc_rule_step st toks src .group groupBody b
    (fun c hc => group_raw_step st toks src c (hY c hc) (hN c hc))

end seedbed_python.parser
