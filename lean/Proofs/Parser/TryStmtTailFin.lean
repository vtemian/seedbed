import Proofs.Parser.TryStmtLoopStar
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem sq_optref_hit_none (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (q e : Nat) (t : Spec.PTree Spec.Value) (f : Nat)
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] q N) (.ok t e))
    (h : SQ st src toks f rest (acc ++ [.opt (some t)]) e = none) :
    SQ st src toks f (.opt (.ref N) :: rest) acc q = none := by
  rw [SQ_opt_ref]
  cases ha : Spec.run (Spec.grammar st) src toks f [] q N with
  | none => rfl
  | some a' =>
    rw [eventually_unique (mono_run st src toks q N) hev f ha]
    exact h

theorem sq_optref_miss_none (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (q : Nat) (f : Nat)
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] q N) .fail)
    (h : SQ st src toks f rest (acc ++ [.opt none]) q = none) :
    SQ st src toks f (.opt (.ref N) :: rest) acc q = none := by
  rw [SQ_opt_ref]
  cases ha : Spec.run (Spec.grammar st) src toks f [] q N with
  | none => rfl
  | some a' =>
    rw [eventually_unique (mono_run st src toks q N) hev f ha]
    simpa [fsOptRefK] using h

end

def tryTailFinM (source : Slice U8) (state1 : Parser) (budget : Usize)
    (orelse : alloc.vec.Vec tree.NodeId) (after_else : Usize) :
    Result (core.result.Result compound.TryTail error.ParseError × Parser) := do
  let (r1, state2) ← compound.parse_finally_block source state1 after_else budget
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none =>
      ok (core.result.Result.Ok
        { orelse, finalbody := (alloc.vec.Vec.new tree.NodeId), «end» := after_else }, state2)
    | some hit =>
      ok (core.result.Result.Ok { orelse, finalbody := hit.value, «end» := hit.«end» }, state2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        compound.TryTail (core.convert.FromSame error.ParseError) residual
    ok (r2, state2)

def FinPost (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (a : Usize) (f : Nat) (G : Nat → Option (Spec.Res Spec.Value))
    (mk : Option (List Spec.Node) → Spec.PTree Spec.Value) (orelse : alloc.vec.Vec tree.NodeId)
    (os : List Spec.Node) (s' : Parser) :
    core.result.Result compound.TryTail error.ParseError → Prop
  | .Ok t => t.orelse = orelse ∧ a.val ≤ t.«end».val ∧ t.«end».val ≤ toks.val.length ∧
      (t.«end».val = a.val ∨ NotEof toks t.«end».val) ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧ MeansAll (viewOf s') orelse.val os ∧
      ∃ fo, Eventually G (.ok (mk fo) t.«end».val) ∧ MeansAll (viewOf s') t.finalbody.val (fo.getD [])
  | .Err (.InvalidSyntax _) => Eventually G .error
  | .Err (.TooDeep _) => G f = none
  | .Err .TooLarge => (viewOf s').Big

theorem try_tail_fin_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (he : EndsEof toks) (x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (a : Usize)
    (hfit : SeedsFit .finally_block seeds a.val) (hlt : a.val < toks.val.length)
    (hF : ListSpec st toks src .finally_block compound.parse_finally_block x)
    (acc : List (Spec.PTree Spec.Value)) (orelse : alloc.vec.Vec tree.NodeId) (os : List Spec.Node)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hmo : MeansAll (viewOf s) orelse.val os) :
    tryTailFinM src s x orelse a ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      FinPost st toks src seeds a f
        (fun n => SQ st (specSrc src) (specToks toks) n [.opt (.ref .finally_block)] acc a.val)
        (fun fo => .seq (acc ++ [optT fo])) orelse os s' r ⦄ := by
  unfold tryTailFinM
  step with hF seeds s a he hfit hg hlt hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h1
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
      refine ⟨b1, b2, ?_⟩
      cases e with
      | InvalidSyntax o => exact ev_optref_error st _ _ .finally_block [] acc a.val (ev_run b6)
      | TooDeep o =>
        exact optref_none_at st _ _ .finally_block [] acc a.val f
          (run_none_of_parseRule (parseRule_none_le st _ _ hf b6))
      | TooLarge => exact b6
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      refine ⟨b1, b2, rfl, Nat.le_refl _, hlt.le, Or.inl rfl, b5, b7, hmo.grow b2.2, none,
        ev_optref_fail st _ _ .finally_block [] acc a.val (ev_run b6)
          (eventually_const (fun n => by rw [SQ_nil]; rfl)), MeansAll.nil _⟩
    | some hit =>
      simp only []
      obtain ⟨os', hsF, hmF⟩ := b6
      obtain ⟨c1, c2, c3, c4⟩ := b3
      step*
      refine ⟨b1, b2, rfl, c1, c2, Or.inr b4, b5, b7, hmo.grow b2.2, some os',
        lift_optref_hit_ev st _ _ .finally_block [] acc a.val _ _ (ev_run hsF)
          (eventually_const (fun n => by rw [SQ_nil]; rfl)), hmF⟩

end seedbed_python.parser
