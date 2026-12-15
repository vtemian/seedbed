import Proofs.Parser.DefinitionClassTail
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem lift_optseq_hit (items rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p q : Nat) (t : Spec.PTree Spec.Value) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hev : Eventually (fun n => SQ st src toks n items [] p) (.ok t q))
    (h : Agree (fun n => SQ st src toks n rest (acc ++ [.opt (some t)]) q) f Q L r) :
    Agree (fun n => SQ st src toks n (.opt (.seq items) :: rest) acc p) f Q L r := by
  simp only [sq_opt_seq]
  exact agree_bind (sq_mono st src toks items [] p) hev h

theorem lift_optseq_miss (items rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (p : Nat) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hev : Eventually (fun n => SQ st src toks n items [] p) .fail)
    (h : Agree (fun n => SQ st src toks n rest (acc ++ [.opt none]) p) f Q L r) :
    Agree (fun n => SQ st src toks n (.opt (.seq items) :: rest) acc p) f Q L r := by
  simp only [sq_opt_seq]
  exact agree_bind (sq_mono st src toks items [] p) hev h

end

def classRest (source : Slice U8) (state1 : Parser) (t : token.Token)
    (type_params : alloc.vec.Vec tree.NodeId) (lpar pos x : Usize) (decorators : Slice tree.NodeId) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r1, state2) ← definition.class_arguments source state1 lpar x
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    let (arguments, colon) ←
      match val1 with
      | none =>
        ok (({ bases := alloc.vec.Vec.new tree.NodeId, keywords := alloc.vec.Vec.new tree.NodeId } :
          definition.ClassArguments), lpar)
      | some hit => ok (hit.value, hit.«end»)
    classTail source state2 t type_params arguments colon pos x decorators
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state2)

theorem class_rest_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .class_def_raw seeds pos.val) (he : EndsEof toks)
    (hA : ArgsSpec st toks src .arguments expression.parse_arguments x)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (s s1 : Parser) (t : token.Token) (i lpar : Usize)
    (type_params : alloc.vec.Vec tree.NodeId) (decs : Slice tree.NodeId)
    (tvs dv : List Spec.Node) (optT : Spec.PTree Spec.Value)
    (hlp : pos.val + 2 ≤ lpar.val) (hti : i.val < toks.val.length)
    (htr : t.range = (toks.val[i.val]'hti).range)
    (hg1 : Good toks s1) (hgr : Grow s s1) (hml : s1.memo.val.length = toks.val.length)
    (hmem : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val)
    (hmt : MeansAll (viewOf s1) type_params.val tvs) (hmd : MeansAll (viewOf s1) decs.val dv)
    (hT : Spec.orelseOf optT = some tvs) :
    classRest src s1 t type_params lpar pos x decs ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n [.opt (.seq classGroup), .tok .Colon, .ref .block]
          [.tok pos.val, .tok i.val, optT] lpar.val) f
        (ClassQ st (specSrc src) (specToks toks) pos.val dv) s r s' ⦄ := by
  unfold classRest
  step with class_arguments_spec st toks src seeds lpar x f hf he
    (fun q hq => SeedsFit.later hfit (by scalar_tac)) hA s1 hg1 hml hmem hms as ⟨r1, s2, a1, a2, a3, a4, a5⟩
  step as ⟨cf1, hcf1⟩
  cases cf1 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf1
      subst hcf1
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨a1, hgr.trans a2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o => exact ev_optseq_error st _ _ _ _ _ _ a5
      | TooDeep o => exact optseq_none st _ _ _ _ _ _ _ a5
      | TooLarge => exact a5
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only [bind_ok]
      step with class_tail_spec st toks src seeds hr pos x f hf hfit he hB s s2 t i lpar type_params
        ⟨alloc.vec.Vec.new tree.NodeId, alloc.vec.Vec.new tree.NodeId⟩ decs [] [] tvs dv optT (.opt none)
        (by scalar_tac) hti htr a1 (hgr.trans a2) (by rw [a2.1]; exact hml) a4.1 a4.2
        (by simpa [alloc.vec.Vec.new] using MeansAll.nil _) (by simpa [alloc.vec.Vec.new] using MeansAll.nil _)
        (hmt.grow a2.2) (hmd.grow a2.2)
        (fun q bs => class_actions st _ _ pos.val q _ _ _ _ _ _ _ _ _ hT rfl)
        as ⟨r', s', h⟩
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := h
      exact ⟨t1, t2, t3, t4, t5, lift_optseq_miss st _ _ _ _ _ _ _ a5 t6⟩
    | some hit =>
      simp only [bind_ok]
      obtain ⟨tt, bs, ks, hev, hG, hmb, hmk⟩ := a5
      step with class_tail_spec st toks src seeds hr pos x f hf hfit he hB s s2 t i hit.«end» type_params
        hit.value decs bs ks tvs dv optT (.opt (some tt))
        (by have := a3.1; scalar_tac) hti htr a1 (hgr.trans a2) (by rw [a2.1]; exact hml) a4.1 a4.2
        hmb hmk (hmt.grow a2.2) (hmd.grow a2.2)
        (fun q bs' => class_actions st _ _ pos.val q _ _ _ _ _ _ _ _ _ hT hG)
        as ⟨r', s', h⟩
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := h
      exact ⟨t1, t2, t3, t4, t5, lift_optseq_hit st _ _ _ _ _ _ _ _ _ hev t6⟩

end seedbed_python.parser
