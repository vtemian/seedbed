import Proofs.Parser.PositionalPatternsLoop
import Proofs.Grammar
import Proofs.Parser.StarNamedExpressions
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def positionalPatternsAlt : Spec.Peg Spec.Rule :=
  .seq [.gather (.tok .Comma) (.ref .pattern)]

def positionalPatternsBody : ListFn := fun source state pos val => do
  let (r1, state1) ← pattern.parse_pattern source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none => do
      let r2 ← parser.no_match (alloc.vec.Vec tree.NodeId)
      ok (r2, state1)
    | some first => do
      let s ← parser.first_item first.value first.«end»
      let (r2, state2) ← pattern.repeat_positional_pattern source state1 val s
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 => do
        let r3 ← parser.matched val2.items val2.«end»
        ok (r3, state2)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit (alloc.vec.Vec tree.NodeId))) (core.convert.FromSame error.ParseError) residual
        ok (r3, state2)
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit (alloc.vec.Vec tree.NodeId))) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_positional_patterns_eq :
    pattern.parse_positional_patterns = viaDescendL positionalPatternsBody := by
  funext src s pos x
  unfold pattern.parse_positional_patterns viaDescendL positionalPatternsBody
  rfl

theorem positional_patterns_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) :
    ∀ items, (Spec.grammar st).action src toks .positional_patterns p q
      (.alt 0 (.seq [.list items])) = .nodes (Spec.nodesOf items) := by
  intro items
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.positionalPatternsAction]

theorem positional_patterns_body (st : Spec.Stubs) : (Spec.grammar st).body .positional_patterns =
    .choice ([] ++ [positionalPatternsAlt]) := rfl

theorem positional_patterns_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .positional_patterns = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem positional_patterns_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit .pattern seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length)
    (hS : RuleSpec st toks src .pattern pattern.parse_pattern y) :
    AltSpecV st toks src seeds pos positionalPatternsBody y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n positionalPatternsAlt) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .positional_patterns pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold positionalPatternsBody
  step with hS seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ .pattern _ _ hf _ g6) (Q := fun _ _ => True)
    (fun _ _ _ => trivial)
  have ht1 := g1.1
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      exact gatherV_err st src _ .Comma .pattern _ _ _ _ hAA
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
        gatherV_none st src _ .Comma .pattern _ _ _ _ hAA⟩
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      have hadv : pos.val < first.«end».val := by
        have hpl : pos.val ≤ (specToks toks).length := by
          simp only [specToks, List.length_map]
          exact Nat.le_of_lt hp
        exact specAns_adv st _ _ .pattern pos.val _ _ rfl hpl hsa
      obtain ⟨g31, g32, g33⟩ := g3
      step with first_item_content as ⟨q0, hq0, hq0i⟩
      obtain ⟨items0, e0⟩ := q0
      simp only [] at hq0 hq0i
      subst hq0
      step with positional_gather_step st toks src seeds hr y f first.«end»
        (fun e he' => tok_then_alt st toks src seeds .Comma .pattern
          pattern.parse_pattern e y f
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) he hf
          (SeedsFit.later hfit (by scalar_tac)) hS) s1 first (.val (.node av)) items0 hq0i (Nat.le_refl _)
        g32 g4 g1 (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, b1, b2, b3⟩
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          subst_vars
          refine ⟨b1, g2.trans b2, trivial, trivial, trivial, ?_⟩
          cases e with
          | InvalidSyntax o =>
            exact gatherR_error st src _ .Comma .pattern _ _ _ _ _ hev b3
          | TooDeep o =>
            exact gatherR_none st src _ .Comma .pattern _ _ f _ _ _ hev b3
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ := b3
        simp only []
        have hlen := iterAns_len _ _ _ _ _ _ c8
        have hcl := collects_length c7
        simp only [List.length_cons, List.length_map] at hlen
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (some _)›
        have hrest : Eventually (fun n => SQ st (specSrc src) (specToks toks) n
            [] ([] ++ [.list (.val (.node av) :: acc'.map gUnwrap)]) val1.«end».val)
            (.ok (.seq [.list (.val (.node av) :: acc'.map gUnwrap)]) val1.«end».val) :=
          eventually_const (fun n => by simp [SQ_nil])
        refine ⟨b1, g2.trans b2, ⟨by scalar_tac, c1.1, Or.inl ?_, ?_⟩, ?_, ⟨c4, c5⟩,
          .seq [.list (.val (.node av) :: acc'.map gUnwrap)],
          gatherR_ok st src toks .Comma .pattern _ _ _ _ _ _ _ hev c8 hrest,
          Spec.nodesOf (.val (.node av) :: acc'.map gUnwrap), ?_, ?_⟩
        · simp only [c6, List.length_cons, hcl]
          scalar_tac
        · intro id hid
          simp only [c6, List.mem_cons] at hid
          rcases hid with rfl | hid
          · exact Nat.lt_of_lt_of_le g33 (b2.2.1.length_le)
          · exact collects_lt c7 id hid
        · obtain ⟨h0, h1, h2⟩ := c3
          exact ⟨h0, h1, fun hk => by simp [hk, Spec.isLayoutKind] at h2⟩
        · exact positional_patterns_actions st _ pos.val _ _
        · simp only [c6, collects_nodesOf c7, Spec.nodesOf]
          exact meansAll_cons (hmv.grow b2.2) c7

theorem positional_patterns_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hS : RuleSpec st toks src .pattern pattern.parse_pattern x) :
    RawSpecL st toks src .positional_patterns positionalPatternsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altV st toks src seeds .positional_patterns _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specV st toks src seeds pos x _ _ _ 0 _
      (positional_patterns_alt st toks src seeds pos x _ (by scalar_tac)
        (SeedsFit.lower hfit (by decide)) he hr hp hS))
  rw [chain_run st _ _ .positional_patterns pos.val [] positionalPatternsAlt
    (positional_patterns_not_leftRec st) (positional_patterns_body st) n]
  rfl

theorem parse_positional_patterns_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .pattern pattern.parse_pattern c) :
    ListSpec st toks src .positional_patterns pattern.parse_positional_patterns b := by
  rw [parse_positional_patterns_eq]
  exact desc_list_step st toks src .positional_patterns positionalPatternsBody b
    (fun c hc => positional_patterns_raw_step st toks src hr c (hS c hc))

end seedbed_python.parser
