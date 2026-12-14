import Proofs.Parser.TPrimaryCall2
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def atomTailP : Hit tree.NodeId → RuleFn := fun hit src state1 _pos x => do
  let (r1, state2) ← target.followed_by_lookahead src state1 hit.«end» x
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    if val1
    then ok (core.result.Result.Ok (some hit), state2)
    else
      let r2 ← parser.no_match tree.NodeId
      ok (r2, state2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state2)

theorem tp_atom_eq : target.t_primary_atom = refThen expression.parse_atom atomTailP := by
  funext src s pos x
  unfold target.t_primary_atom refThen atomTailP
  congr 1
  funext ⟨r, s1⟩
  cases r with
  | Ok o =>
    cases o with
    | none => simp [core.result.Result.Insts.CoreOpsTry.branch]
    | some hit =>
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      rfl
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch]

theorem tp_raw_eq : target.t_primary_raw = orElse (seedThen .TPrimary attrTailP)
    (orElse (seedThen .TPrimary subTailP) (orElse (seedThen .TPrimary genTailP)
      (orElse (seedThen .TPrimary callTailP) (refThen expression.parse_atom atomTailP)))) := by
  funext src s pos x
  unfold target.t_primary_raw orElse
  rw [tp_attribute_eq, tp_subscript_eq, tp_generator_eq, tp_call_eq, tp_atom_eq]
  rfl

theorem tp_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .TPrimary = target.t_primary_raw src s pos x := by
  unfold memo_dispatch
  rfl

def tpAtomAlt : Spec.Peg Spec.Rule := .seq [.ref .atom, .ahead (.ref .t_lookahead)]

theorem atom_tailP_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks)
    (hL : LookaheadSpec st toks src x) (hlk : ∀ q, pos.val ≤ q → SeedsFit .t_lookahead seeds q) :
    Tail2 st toks src seeds pos x [.ahead (.ref .t_lookahead)] atomTailP f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .t_primary pos.val nodes (.alt 4 t) hit) := by
  intro hlater s left lv hg hml hm hms hmv hpq hqle hqlt hn0 hsol
  have hFfun : (fun n => SQ st (specSrc src) (specToks toks) n [.ahead (.ref .t_lookahead)]
      [.val (.node lv)] left.«end».val) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] left.«end».val .t_lookahead).bind
        (aheadK (.seq [.val (.node lv), .empty]) left.«end».val) := by
    funext n
    simp only [SQ_ahead, List.cons_append, List.nil_append]
  rw [hFfun]
  unfold atomTailP
  step with followed_spec st toks src x hL seeds s left.«end» he (hlk _ hpq) hg hqlt hml hm hms
    as ⟨r1, s1, g1, g2, g5, g6, g7⟩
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
      exact ⟨g1, g2, trivial, trivial, trivial, ak_err st toks src _ _ _ hf _ _ _ _ g6⟩
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, ak_none st toks src _ _ _ g6⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨w', q2, hsa⟩ := g6
      step*
      exact ⟨g1, g2, ⟨hpq, hqle, lt_of_lt_of_le hn0 g2.2.1.length_le⟩, hsol, ⟨g5, g7⟩,
        .seq [.val (.node lv), .empty], ak_some st toks src _ _ _ _ _ hsa,
        ⟨lv, tp_atom_action st _ _ _ _ _, hmv.grow g2.2⟩⟩

theorem bx_atom_alt (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat)
    (b : Spec.Res Spec.Value) (hA : (Spec.grammar st).leader .atom ≠ some .t_primary)
    (hK : (Spec.grammar st).leader .t_lookahead ≠ some .t_primary) :
    bx st src toks .t_primary p b n tpAtomAlt = cx st src toks p n tpAtomAlt := by
  simp only [bx, cx, tpAtomAlt, Spec.exec, Spec.execSeq, Spec.seedFor, reduceCtorEq, false_and,
    ↓reduceIte, N_drop st src toks .t_primary p b _ hA, N_drop st src toks .t_primary p b _ hK]

end seedbed_python.parser
