import Proofs.Parser.ListBase2
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem agreeV_of_node_err {F : Nat → Option (Spec.Res Spec.Value)} {f : Nat}
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    {Q' : Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop} {L : Prop}
    {e : error.ParseError} (h : Agree F f Q L (.Err e)) : AgreeV F f Q' L (.Err e) := by
  cases e <;> exact h

theorem agreeV_of_agreesL {st : Spec.Stubs} {src : List Nat} {toks : List Spec.Tok} {r : Spec.Rule}
    {q f : Nat} {nodes : View} {Q : Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop}
    {res : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError}
    (h : AgreesL st src toks r q f nodes res)
    (hq : ∀ vs hit, MeansAll nodes hit.value.val vs → Q (.val (.nodes vs)) hit) :
    AgreeV (fun n => Spec.run (Spec.grammar st) src toks n [] q r) f Q nodes.Big res := by
  match res, h with
  | .Ok none, h => exact ev_run h
  | .Ok (some hit), ⟨v, h1, h2⟩ => exact ⟨_, ev_run h1, hq v hit h2⟩
  | .Err (.InvalidSyntax _), h => exact ev_run h
  | .Err (.TooDeep _), h => exact run_none_of_parseRule h
  | .Err .TooLarge, h => exact h

def statementBody : ListFn := fun source state pos val => do
  let (r1, state1) ← statement.parse_compound_stmt source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none => statement.parse_simple_stmts source state1 pos val
    | some hit =>
      let v ← action.singleton_seq hit.value
      let r2 ← parser.matched v hit.«end»
      ok (r2, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit (alloc.vec.Vec tree.NodeId)))
        (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_statement_eq : statement.parse_statement = viaDescendL statementBody := by
  funext src s pos x
  unfold statement.parse_statement viaDescendL statementBody
  rfl


theorem statement_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p : Nat) :
    (∀ q a, (Spec.grammar st).action src toks .statement p q (.alt 0 (.seq [.val (.node a)])) = .nodes [a]) ∧
    (∀ q vs, (Spec.grammar st).action src toks .statement p q (.alt 1 (.seq [.val (.nodes vs)])) = .nodes vs) := by
  refine ⟨fun q a => ?_, fun q vs => ?_⟩
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.statementAction]
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.statementAction]

theorem statement_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hfit : SeedsFit .statement seeds pos.val)
    (hC : StmtSpec st toks src .compound_stmt statement.parse_compound_stmt x)
    (hS : ListSpec st toks src .simple_stmts statement.parse_simple_stmts x) :
    AltSpecV st toks src seeds pos statementBody x
      (fun n => (cx st (specSrc src) (specToks toks) pos.val n (passAlt .compound_stmt)).bind
        (chooseNext 0 ((cx st (specSrc src) (specToks toks) pos.val n (passAlt .simple_stmts)).bind
          (chooseNext 1 (some .fail))))) f
      (ActQL st (specSrc src) (specToks toks) .statement pos.val) := by
  intro s hg hml hm hms
  unfold statementBody
  step with hC seeds s pos he (SeedsFit.lower hfit (by simp [rank])) hg hp hml hm hms as
    ⟨r1, s1, h1⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  have hF0 : (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .compound_stmt)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .compound_stmt).bind
        (tailRes (fun tr => .seq [tr])) := funext (fun n => passX st _ _ pos.val n .compound_stmt)
  have hA0 := agree_tail (k := fun tr => .seq [tr])
    (Q' := fun t hit => ∃ v, t = .seq [.val (.node v)] ∧ Means (viewOf s1) hit.value v)
    (agree_of_agrees (agrees_fuel_le st _ _ .compound_stmt _ _ hf _ a6)
      (Q := fun t hit => ∃ v, t = .val (.node v) ∧ Means (viewOf s1) hit.value v) (fun v _ h => ⟨v, rfl, h⟩))
    (fun t hit ⟨v, htv, hmv⟩ => ⟨v, by rw [htv], hmv⟩)
  rw [← hF0] at hA0
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨a1, a2, trivial, trivial, trivial, agreeV_first (agreeV_of_node_err hA0) (by simp [resErr])⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step with hS seeds s1 pos he (SeedsFit.lower hfit (by simp [rank])) a1 hp (by rw [a2.1]; exact hml) a5 a7
        as ⟨r2, s2, h2⟩
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
      have hF1 : (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .simple_stmts)) = fun n =>
          (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .simple_stmts).bind
            (tailRes (fun tr => .seq [tr])) := funext (fun n => passX st _ _ pos.val n .simple_stmts)
      have hA1 := agreeV_tail (k := fun tr => .seq [tr])
        (Q' := fun t hit => ActQL st (specSrc src) (specToks toks) .statement pos.val (viewOf s2) (.alt 1 t) hit)
        (agreeV_of_agreesL (agreesL_fuel_le st _ _ .simple_stmts _ _ hf _ b6)
          (Q := fun t hit => ∃ vs, t = .val (.nodes vs) ∧ MeansAll (viewOf s2) hit.value.val vs)
          (fun vs _ h => ⟨vs, rfl, h⟩))
        (fun t hit ⟨vs, htv, hmv⟩ => ⟨vs, by rw [htv]; exact (statement_actions st _ pos.val).2 _ vs, hmv⟩)
      rw [← hF1] at hA1
      have hn : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .compound_stmt)) .fail :=
        hA0
      exact ⟨b1, a2.trans b2, b3, b4, IfOk.and b5 b7,
        agreeV_next (cx_mono st _ _ pos.val _) hn (agreeV_last hA1)⟩
    | some hit =>
      simp only []
      step with singleton_seq_content hit.value as ⟨v, hv⟩
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (some _)›
      obtain ⟨t, hev, vv, htv, hmv⟩ := hA0
      subst htv
      obtain ⟨h31, h32, h33⟩ := a3
      refine ⟨a1, a2, ⟨h31, h32, Or.inr (by simp [hv]), ?_⟩, a4, ⟨a5, a7⟩, ?_⟩
      · intro id hid
        simp only [hv, List.mem_singleton] at hid
        subst hid
        exact h33
      · have h0 : AgreeV (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .compound_stmt)) f
            (fun t hit' => ActQL st (specSrc src) (specToks toks) .statement pos.val (viewOf s1) (.alt 0 t) hit') (viewOf s1).Big
            (core.result.Result.Ok (some (⟨v, hit.«end»⟩ : Hit (alloc.vec.Vec tree.NodeId)))) :=
          ⟨.seq [.val (.node vv)], hev, [vv], (statement_actions st _ pos.val).1 _ _, by
            simp only []
            rw [hv]; exact MeansAll.single hmv⟩
        exact agreeV_first h0 (by simp)

theorem statement_body (st : Spec.Stubs) : (Spec.grammar st).body .statement =
    .choice ([passAlt .compound_stmt] ++ [passAlt .simple_stmts]) := rfl

theorem statement_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .statement = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem statement_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize)
    (hC : StmtSpec st toks src .compound_stmt statement.parse_compound_stmt x)
    (hS : ListSpec st toks src .simple_stmts statement.parse_simple_stmts x) :
    RawSpecL st toks src .statement statementBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altV st toks src seeds .statement _ x pos s _ (fun n => ?_) hg hml hm hms
    (statement_alt st toks src seeds pos x _ (by scalar_tac) he hp hfit hC hS)
  rw [chain_run st _ _ .statement pos.val [passAlt .compound_stmt] (passAlt .simple_stmts)
    (statement_not_leftRec st) (statement_body st) n]
  rfl

theorem parse_statement_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (_hr : Room toks)
    (hC : ∀ c, c.val + 1 = b.val → StmtSpec st toks src .compound_stmt statement.parse_compound_stmt c)
    (hS : ∀ c, c.val + 1 = b.val → ListSpec st toks src .simple_stmts statement.parse_simple_stmts c) :
    ListSpec st toks src .statement statement.parse_statement b := by
  rw [parse_statement_eq]
  exact desc_list_step st toks src .statement statementBody b
    (fun c hc => statement_raw_step st toks src c (hC c hc) (hS c hc))

end seedbed_python.parser
