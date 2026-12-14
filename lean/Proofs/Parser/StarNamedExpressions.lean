import Proofs.Parser.StarNamedLoop
import Proofs.Grammar
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem specAns_adv (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (r : Spec.Rule)
    (p q : Nat) (v : Spec.Value) (hadv : Spec.Rule.advances r = true) (hp : p ≤ toks.length)
    (h : SpecAns st src toks r p (.matched v q)) : p < q := by
  obtain ⟨n0, hn⟩ := h
  exact Spec.parseRule_adv st src toks r p n0 q v hp hadv (hn n0 (Nat.le_refl n0))

def starNamedExpressionsAlt : Spec.Peg Spec.Rule :=
  .seq [.gather (.tok .Comma) (.ref .star_named_expression), .opt (.tok .Comma)]

def starNamedExpressionsBody : ListFn := fun source state pos val => do
  let (r1, state1) ← expression.parse_star_named_expression source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none => do
      let r2 ← parser.no_match (alloc.vec.Vec tree.NodeId)
      ok (r2, state1)
    | some first => do
      let s ← parser.first_item first.value first.«end»
      let (r2, state2) ← expression.repeat_star_named_expression source state1 val s
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 => do
        let «end» ← parser.optional state2 val2.«end» token.TokenKind.Comma
        let r3 ← parser.matched val2.items «end»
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

theorem parse_star_named_expressions_eq :
    expression.parse_star_named_expressions = viaDescendL starNamedExpressionsBody := by
  funext src s pos x
  unfold expression.parse_star_named_expressions viaDescendL starNamedExpressionsBody
  rfl

theorem star_named_expressions_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) :
    ∀ items o, (Spec.grammar st).action src toks .star_named_expressions p q
      (.alt 0 (.seq [.list items, .opt o])) = .nodes (Spec.nodesOf items) := by
  intro items o
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.starNamedExpressionsAction]

theorem star_named_expressions_body (st : Spec.Stubs) : (Spec.grammar st).body .star_named_expressions =
    .choice ([] ++ [starNamedExpressionsAlt]) := rfl

theorem star_named_expressions_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .star_named_expressions = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem star_named_expressions_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit .star_named_expression seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length)
    (hS : RuleSpec st toks src .star_named_expression expression.parse_star_named_expression y) :
    AltSpecV st toks src seeds pos starNamedExpressionsBody y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n starNamedExpressionsAlt) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .star_named_expressions pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold starNamedExpressionsBody
  step with hS seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ .star_named_expression _ _ hf _ g6) (Q := fun _ _ => True)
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
      exact gatherV_err st src _ .Comma .star_named_expression _ _ _ _ hAA
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
        gatherV_none st src _ .Comma .star_named_expression _ _ _ _ hAA⟩
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      have hadv : pos.val < first.«end».val := by
        have hpl : pos.val ≤ (specToks toks).length := by
          simp only [specToks, List.length_map]
          exact Nat.le_of_lt hp
        exact specAns_adv st _ _ .star_named_expression pos.val _ _ rfl hpl hsa
      obtain ⟨g31, g32, g33⟩ := g3
      step with first_item_content as ⟨q0, hq0, hq0i⟩
      obtain ⟨items0, e0⟩ := q0
      simp only [] at hq0 hq0i
      subst hq0
      step with star_gather_step st toks src seeds hr y f first.«end»
        (fun e he' => tok_then_alt st toks src seeds .Comma .star_named_expression
          expression.parse_star_named_expression e y f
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
            exact gatherR_error st src _ .Comma .star_named_expression _ _ _ _ _ hev b3
          | TooDeep o =>
            exact gatherR_none st src _ .Comma .star_named_expression _ _ f _ _ _ hev b3
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ := b3
        simp only []
        have ht2 := b1.1
        step with optional_comma s2 val1.«end» as ⟨e2, he2⟩
        obtain ⟨o1, o2, o3, o4⟩ := optional_comma_post toks s2 he ht2 val1.«end» e2 c3 c1.1 he2
        have hlen := iterAns_len _ _ _ _ _ _ c8
        have hcl := collects_length c7
        simp only [List.length_cons, List.length_map] at hlen
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (some _)›
        have hrest : Eventually (fun n => SQ st (specSrc src) (specToks toks) n
            [.opt (.tok .Comma)] ([] ++ [.list (.val (.node av) :: acc'.map gUnwrap)]) val1.«end».val)
            (.ok (.seq [.list (.val (.node av) :: acc'.map gUnwrap), .opt
              (if Spec.kindAt (specToks toks) val1.«end».val = some .Comma
                then some (.tok val1.«end».val) else none)]) e2.val) := by
          rcases o4 with ⟨hk, hee⟩ | ⟨hk, hee⟩
          · exact eventually_const (fun n => by rw [sq_comma]; simp [hk, hee])
          · have hv : e2.val = val1.«end».val := by rw [hee]
            exact eventually_const (fun n => by rw [sq_comma]; simp [hk, hv])
        refine ⟨b1, g2.trans b2, ⟨by scalar_tac, by scalar_tac, Or.inl ?_, ?_⟩, ?_, ⟨c4, c5⟩,
          .seq [.list (.val (.node av) :: acc'.map gUnwrap), .opt
            (if Spec.kindAt (specToks toks) val1.«end».val = some .Comma
              then some (.tok val1.«end».val) else none)],
          gatherR_ok st src toks .Comma .star_named_expression _ _ _ _ _ _ _ hev c8 hrest,
          Spec.nodesOf (.val (.node av) :: acc'.map gUnwrap), ?_, ?_⟩
        · simp only [c6, List.length_cons, hcl]
          scalar_tac
        · intro id hid
          simp only [c6, List.mem_cons] at hid
          rcases hid with rfl | hid
          · exact Nat.lt_of_lt_of_le g33 (b2.2.1.length_le)
          · exact collects_lt c7 id hid
        · obtain ⟨h0, h1, h2⟩ := o1
          exact ⟨h0, h1, fun hk => by simp [hk, Spec.isLayoutKind] at h2⟩
        · exact star_named_expressions_actions st _ pos.val _ _ _
        · simp only [c6, collects_nodesOf c7, Spec.nodesOf]
          exact meansAll_cons (hmv.grow b2.2) c7

theorem star_named_expressions_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hS : RuleSpec st toks src .star_named_expression expression.parse_star_named_expression x) :
    RawSpecL st toks src .star_named_expressions starNamedExpressionsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altV st toks src seeds .star_named_expressions _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specV st toks src seeds pos x _ _ _ 0 _
      (star_named_expressions_alt st toks src seeds pos x _ (by scalar_tac)
        (SeedsFit.lower hfit (by simp [rank])) he hr hp hS))
  rw [chain_run st _ _ .star_named_expressions pos.val [] starNamedExpressionsAlt
    (star_named_expressions_not_leftRec st) (star_named_expressions_body st) n]
  rfl

theorem parse_star_named_expressions_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .star_named_expression expression.parse_star_named_expression c) :
    ListSpec st toks src .star_named_expressions expression.parse_star_named_expressions b := by
  rw [parse_star_named_expressions_eq]
  exact desc_list_step st toks src .star_named_expressions starNamedExpressionsBody b
    (fun c hc => star_named_expressions_raw_step st toks src hr c (hS c hc))

end seedbed_python.parser
