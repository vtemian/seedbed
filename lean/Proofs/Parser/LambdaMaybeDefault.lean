import Proofs.Parser.LambdaDefaultThen
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def maybeTail (follow : lambda.Follow) (param : tree.NodeId) (value : Option tree.NodeId) (e : Usize)
    (s2 : Parser) :
    Result (core.result.Result (Option (Hit NameDefaultPair)) error.ParseError × Parser) := do
  let b ← lambda.follows s2 e follow
  if b
  then
    let ndp ← action.name_default_pair param value
    let i ← lambda.Follow.width follow
    let i1 ← e + i
    let r2 ← matched ndp i1
    ok (r2, s2)
  else
    let r2 ← no_match NameDefaultPair
    ok (r2, s2)

def maybeThen (follow : lambda.Follow) : PairFnT NameDefaultPair := fun source state pos budget => do
  let (r, state1) ← lambda.parse_lambda_param source state pos budget
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none =>
      let r1 ← no_match NameDefaultPair
      ok (r1, state1)
    | some param =>
      let (r1, state2) ← parameter.parse_default source state1 param.«end» budget
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (value, «end») ←
          match val1 with
          | none => ok (none, param.«end»)
          | some hit => ok (some hit.value, hit.«end»)
        maybeTail follow param.value value «end» state2
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit NameDefaultPair)) (core.convert.FromSame error.ParseError) residual
        ok (r2, state2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit NameDefaultPair)) (core.convert.FromSame error.ParseError) residual
    ok (r1, state1)

theorem param_maybe_default_then_eq (src : Slice U8) (s : Parser) (pos b : Usize) (follow : lambda.Follow) :
    lambda.param_maybe_default_then src s pos b follow = maybeThen follow src s pos b := by
  unfold lambda.param_maybe_default_then maybeThen maybeTail
  rfl

theorem maybe_tail_spec (s2 : Parser) (param : tree.NodeId) (value : Option tree.NodeId) (e : Usize)
    (follow : lambda.Follow) (hlen : e.val + 1 ≤ Usize.max) :
    maybeTail follow param value e s2 ⦃ r s' => s' = s2 ∧
      ((∃ h : e.val < s2.tokens.val.length, (s2.tokens.val[e.val]).kind = followKind follow) →
        ∃ i1 : Usize, i1.val = followEnd follow e.val ∧ r = .Ok (some ⟨⟨param, value⟩, i1⟩)) ∧
      ((¬ ∃ h : e.val < s2.tokens.val.length, (s2.tokens.val[e.val]).kind = followKind follow) →
        r = .Ok none) ⦄ := by
  unfold maybeTail
  step with follows_exact s2 e follow as ⟨bb, hbb⟩
  split
  · rename_i hb
    have hpair : action.name_default_pair param value = ok ⟨param, value⟩ := rfl
    rw [hpair]
    simp only [bind_ok]
    step with follow_width_exact follow as ⟨w, hw⟩
    have hw1 : w.val ≤ 1 := by rw [hw]; cases follow <;> simp [followEnd]
    step as ⟨i1, hi1⟩
    step as ⟨r3, hr3⟩
    subst hr3
    refine ⟨fun _ _ => ⟨i1, ?_, rfl⟩, fun h => absurd (hbb.mp hb) h⟩
    rw [hi1, hw]; cases follow <;> simp [followEnd]
  · rename_i hb
    step*

end seedbed_python.parser
