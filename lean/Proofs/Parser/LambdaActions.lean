import Proofs.Parser.LambdaBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

@[step]
theorem name_default_pair_spec (arg : tree.NodeId) (value : Option tree.NodeId) :
    action.name_default_pair arg value ⦃ p => p = { arg := arg, value := value } ⦄ := by
  simp [action.name_default_pair]

@[step]
theorem slash_with_default_spec (plain : alloc.vec.Vec tree.NodeId)
    (defaults : alloc.vec.Vec NameDefaultPair) :
    action.slash_with_default plain defaults ⦃ p =>
      p = { plain_names := plain, names_with_defaults := defaults } ⦄ := by
  simp [action.slash_with_default]

@[step]
theorem star_etc_spec (vararg : Option tree.NodeId) (kwonlyargs : alloc.vec.Vec NameDefaultPair)
    (kwarg : Option tree.NodeId) :
    action.star_etc vararg kwonlyargs kwarg ⦃ p =>
      p = { vararg := vararg, kwonlyargs := kwonlyargs, kwarg := kwarg } ⦄ := by
  simp [action.star_etc]

@[step]
theorem empty_parts_spec :
    action.empty_parts ⦃ p => partsSz p = 0 ⦄ := by
  simp [action.empty_parts, partsSz, slashOptSz, starOptSz]

@[step]
theorem pair_names_loop_spec (pairs : Slice NameDefaultPair) (names : alloc.vec.Vec tree.NodeId)
    (index : Usize) (hi : index.val ≤ pairs.length)
    (h : names.val.length + (pairs.length - index.val) ≤ Usize.max) :
    action.pair_names_loop pairs names index ⦃ v =>
      v.val.length = names.val.length + (pairs.length - index.val) ⦄ := by
  unfold action.pair_names_loop
  dsimp only
  split
  · step*
    all_goals (simp_all only [List.length_append, List.length_singleton]; scalar_tac)
  · simp only [WP.spec_ok]
    scalar_tac
termination_by pairs.length - index.val
decreasing_by scalar_decr_tac

@[step]
theorem pair_defaults_loop_spec (pairs : Slice NameDefaultPair) (names : alloc.vec.Vec tree.NodeId)
    (index : Usize) (hi : index.val ≤ pairs.length)
    (h : names.val.length + (pairs.length - index.val) ≤ Usize.max) :
    action.pair_defaults_loop pairs names index ⦃ v =>
      v.val.length ≤ names.val.length + (pairs.length - index.val) ⦄ := by
  unfold action.pair_defaults_loop
  dsimp only
  split
  · step as ⟨ndp, hndp⟩
    cases hv : ndp.value with
    | none =>
      simp only
      step*
    | some node =>
      simp only
      step*
      all_goals scalar_tac
  · simp only [WP.spec_ok]
    scalar_tac
termination_by pairs.length - index.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem pair_optional_defaults_loop_spec (pairs : Slice NameDefaultPair)
    (names : alloc.vec.Vec (Option tree.NodeId))
    (index : Usize) (hi : index.val ≤ pairs.length)
    (h : names.val.length + (pairs.length - index.val) ≤ Usize.max) :
    action.pair_optional_defaults_loop pairs names index ⦃ v =>
      v.val.length = names.val.length + (pairs.length - index.val) ⦄ := by
  unfold action.pair_optional_defaults_loop
  dsimp only
  split
  · step*
    all_goals (simp_all only [List.length_append, List.length_singleton]; scalar_tac)
  · simp only [WP.spec_ok]
    scalar_tac
termination_by pairs.length - index.val
decreasing_by scalar_decr_tac

@[step]
theorem pair_names_spec (pairs : Slice NameDefaultPair) (h : pairs.length ≤ Usize.max) :
    action.pair_names pairs ⦃ v => v.val.length = pairs.length ⦄ := by
  unfold action.pair_names
  step with pair_names_loop_spec pairs (alloc.vec.Vec.new tree.NodeId) 0#usize as ⟨v, hv⟩
  simpa using hv

@[step]
theorem pair_defaults_spec (pairs : Slice NameDefaultPair) (h : pairs.length ≤ Usize.max) :
    action.pair_defaults pairs ⦃ v => v.val.length ≤ pairs.length ⦄ := by
  unfold action.pair_defaults
  step with pair_defaults_loop_spec pairs (alloc.vec.Vec.new tree.NodeId) 0#usize as ⟨v, hv⟩
  simpa using hv

@[step]
theorem pair_optional_defaults_spec (pairs : Slice NameDefaultPair) (h : pairs.length ≤ Usize.max) :
    action.pair_optional_defaults pairs ⦃ v => v.val.length = pairs.length ⦄ := by
  unfold action.pair_optional_defaults
  step with pair_optional_defaults_loop_spec pairs (alloc.vec.Vec.new (Option tree.NodeId)) 0#usize as ⟨v, hv⟩
  simpa using hv


@[step]
theorem split_slash_spec (without : alloc.vec.Vec tree.NodeId) (with_default : Option SlashWithDefault)
    (h : without.val.length + slashOptSz with_default ≤ Usize.max) :
    action.split_slash without with_default ⦃ r =>
      r.1.val.length = without.val.length + slashOptSz with_default ∧
        r.2.val.length ≤ slashOptSz with_default ⦄ := by
  unfold action.split_slash
  cases with_default with
  | none => simp [slashOptSz]
  | some sw =>
    simp only [slashOptSz, slashSz] at h ⊢
    step*
    all_goals (simp_all [alloc.vec.Vec.deref]; scalar_tac)

end seedbed_python.parser
