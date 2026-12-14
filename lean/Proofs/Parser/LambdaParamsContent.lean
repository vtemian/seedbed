import Proofs.Parser.LambdaParamsNode
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem pair_names_loop_content (pairs : Slice NameDefaultPair) (names : alloc.vec.Vec tree.NodeId)
    (index : Usize) (hi : index.val ≤ pairs.length)
    (h : names.val.length + (pairs.length - index.val) ≤ Usize.max) :
    action.pair_names_loop pairs names index ⦃ v =>
      v.val = names.val ++ (pairs.val.drop index.val).map (fun t => t.arg) ⦄ := by
  unfold action.pair_names_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨ndp, hndp⟩
    step as ⟨names1, hn1⟩
    step as ⟨index1, hindex1⟩
    step with pair_names_loop_content pairs names1 index1 (by scalar_tac)
      (by simp only [hn1] at *; scalar_tac) as ⟨v, hv⟩
    have hlt' : index.val < pairs.val.length := by scalar_tac
    simp only [hv, hn1, List.append_assoc]
    rw [hindex1, hndp, List.drop_eq_getElem_cons hlt']
    rfl
  · simp only [WP.spec_ok]
    have : pairs.val.length ≤ index.val := by scalar_tac
    rw [List.drop_of_length_le this]
    simp
termination_by pairs.length - index.val
decreasing_by scalar_decr_tac

theorem pair_names_content (pairs : Slice NameDefaultPair) :
    action.pair_names pairs ⦃ v => v.val = pairs.val.map (fun t => t.arg) ⦄ := by
  unfold action.pair_names
  step with pair_names_loop_content pairs (alloc.vec.Vec.new tree.NodeId) 0#usize (by scalar_tac)
    (by simp [alloc.vec.Vec.new]) as ⟨v, hv⟩
  simpa [alloc.vec.Vec.new] using hv

theorem pair_optional_defaults_loop_content (pairs : Slice NameDefaultPair)
    (names : alloc.vec.Vec (Option tree.NodeId)) (index : Usize) (hi : index.val ≤ pairs.length)
    (h : names.val.length + (pairs.length - index.val) ≤ Usize.max) :
    action.pair_optional_defaults_loop pairs names index ⦃ v =>
      v.val = names.val ++ (pairs.val.drop index.val).map (fun t => t.value) ⦄ := by
  unfold action.pair_optional_defaults_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨ndp, hndp⟩
    step as ⟨names1, hn1⟩
    step as ⟨index1, hindex1⟩
    step with pair_optional_defaults_loop_content pairs names1 index1 (by scalar_tac)
      (by simp only [hn1] at *; scalar_tac) as ⟨v, hv⟩
    have hlt' : index.val < pairs.val.length := by scalar_tac
    simp only [hv, hn1, List.append_assoc]
    rw [hindex1, hndp, List.drop_eq_getElem_cons hlt']
    rfl
  · simp only [WP.spec_ok]
    have : pairs.val.length ≤ index.val := by scalar_tac
    rw [List.drop_of_length_le this]
    simp
termination_by pairs.length - index.val
decreasing_by scalar_decr_tac

theorem pair_optional_defaults_content (pairs : Slice NameDefaultPair) :
    action.pair_optional_defaults pairs ⦃ v => v.val = pairs.val.map (fun t => t.value) ⦄ := by
  unfold action.pair_optional_defaults
  step with pair_optional_defaults_loop_content pairs (alloc.vec.Vec.new (Option tree.NodeId)) 0#usize
    (by scalar_tac) (by simp [alloc.vec.Vec.new]) as ⟨v, hv⟩
  simpa [alloc.vec.Vec.new] using hv

theorem pair_defaults_loop_content (pairs : Slice NameDefaultPair) (names : alloc.vec.Vec tree.NodeId)
    (index : Usize) (hi : index.val ≤ pairs.length)
    (h : names.val.length + (pairs.length - index.val) ≤ Usize.max) :
    action.pair_defaults_loop pairs names index ⦃ v =>
      v.val = names.val ++ (pairs.val.drop index.val).filterMap (fun t => t.value) ⦄ := by
  unfold action.pair_defaults_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨ndp, hndp⟩
    have hlt' : index.val < pairs.val.length := by scalar_tac
    cases hv : ndp.value with
    | none =>
      simp only []
      step as ⟨index1, hindex1⟩
      step with pair_defaults_loop_content pairs names index1 (by scalar_tac)
        (by scalar_tac) as ⟨v, hv'⟩
      rw [hv', hindex1, List.drop_eq_getElem_cons hlt', ← hndp]
      simp [hv]
    | some node =>
      simp only []
      step as ⟨names1, hn1⟩
      step as ⟨index1, hindex1⟩
      step with pair_defaults_loop_content pairs names1 index1 (by scalar_tac)
        (by simp only [hn1] at *; scalar_tac) as ⟨v, hv'⟩
      rw [hv', hn1, hindex1, List.drop_eq_getElem_cons hlt', ← hndp]
      simp [hv]
  · simp only [WP.spec_ok]
    have : pairs.val.length ≤ index.val := by scalar_tac
    rw [List.drop_of_length_le this]
    simp
termination_by pairs.length - index.val
decreasing_by all_goals scalar_decr_tac

theorem pair_defaults_content (pairs : Slice NameDefaultPair) :
    action.pair_defaults pairs ⦃ v => v.val = pairs.val.filterMap (fun t => t.value) ⦄ := by
  unfold action.pair_defaults
  step with pair_defaults_loop_content pairs (alloc.vec.Vec.new tree.NodeId) 0#usize (by scalar_tac)
    (by simp [alloc.vec.Vec.new]) as ⟨v, hv⟩
  simpa [alloc.vec.Vec.new] using hv


def slashPlainOf : Option SlashWithDefault → List tree.NodeId
  | none => []
  | some sw => sw.plain_names.val

def slashPairsOf : Option SlashWithDefault → List NameDefaultPair
  | none => []
  | some sw => sw.names_with_defaults.val

def starVarOf : Option StarEtc → Option tree.NodeId
  | none => none
  | some se => se.vararg

def starPairsOf : Option StarEtc → List NameDefaultPair
  | none => []
  | some se => se.kwonlyargs.val

def starKwOf : Option StarEtc → Option tree.NodeId
  | none => none
  | some se => se.kwarg

def SlashMeans (l : View) (o : Option SlashWithDefault) (a : List Spec.Node)
    (ps : List (Spec.Node × Option Spec.Node)) : Prop :=
  MeansAll l (slashPlainOf o) a ∧ MeansPairs l (slashPairsOf o) ps

def StarMeansV (l : View) (o : Option StarEtc) (va : Option Spec.Node)
    (kw : List (Spec.Node × Option Spec.Node)) (ko : Option Spec.Node) : Prop :=
  MeansO l (starVarOf o) va ∧ MeansPairs l (starPairsOf o) kw ∧ MeansO l (starKwOf o) ko

def StarMeans (l : View) : Option StarEtc → Spec.PTree Spec.Value → Prop
  | none, d => d = .opt none
  | some se, d => ∃ vo kwo ko, d = .opt (some (.val (.starEtc vo kwo ko))) ∧ MeansO l se.vararg vo ∧
      MeansPairs l se.kwonlyargs.val kwo ∧ MeansO l se.kwarg ko

theorem StarMeans.parts {l : View} {o : Option StarEtc} {d : Spec.PTree Spec.Value}
    (h : StarMeans l o d) : ∃ va kw ko, StarMeansV l o va kw ko ∧ Spec.starParts d = (va, kw, ko) := by
  cases o with
  | none =>
    simp only [StarMeans] at h
    subst h
    exact ⟨none, [], none, ⟨trivial, MeansPairs.nil _, trivial⟩, rfl⟩
  | some se =>
    obtain ⟨vo, kwo, ko, rfl, h1, h2, h3⟩ := h
    exact ⟨vo, kwo, ko, ⟨h1, h2, h3⟩, rfl⟩

theorem StarMeans.grow {l l' : View} {o : Option StarEtc} {d : Spec.PTree Spec.Value}
    (h : StarMeans l o d) (hs : l.Sub l') : StarMeans l' o d := by
  cases o with
  | none => exact h
  | some se =>
    obtain ⟨vo, kwo, ko, rfl, h1, h2, h3⟩ := h
    exact ⟨vo, kwo, ko, rfl, h1.grow hs, h2.grow hs, h3.grow hs⟩

theorem SlashMeans.grow {l l' : View} {o : Option SlashWithDefault} {a : List Spec.Node}
    {ps : List (Spec.Node × Option Spec.Node)} (h : SlashMeans l o a ps) (hs : l.Sub l') :
    SlashMeans l' o a ps := ⟨h.1.grow hs, h.2.grow hs⟩

theorem split_slash_content (without : alloc.vec.Vec tree.NodeId) (wd : Option SlashWithDefault)
    (h : without.val.length + slashOptSz wd ≤ Usize.max) :
    action.split_slash without wd ⦃ r =>
      r.1.val = without.val ++ slashPlainOf wd ++ (slashPairsOf wd).map (fun t => t.arg) ∧
        r.2.val = (slashPairsOf wd).filterMap (fun t => t.value) ⦄ := by
  unfold action.split_slash
  cases wd with
  | none => simp [slashPlainOf, slashPairsOf, alloc.vec.Vec.new]
  | some sw =>
    simp only [slashOptSz, slashSz] at h
    simp only [slashPlainOf, slashPairsOf]
    step with seq_extend_content without (alloc.vec.Vec.deref sw.plain_names) (by simp [alloc.vec.Vec.deref]; scalar_tac) as ⟨v, hv⟩
    step with pair_names_content (alloc.vec.Vec.deref sw.names_with_defaults) as ⟨v1, hv1⟩
    step with seq_extend_content v (alloc.vec.Vec.deref v1) (by simp [alloc.vec.Vec.deref, hv, hv1]; scalar_tac) as ⟨v2, hv2⟩
    step with pair_defaults_content (alloc.vec.Vec.deref sw.names_with_defaults) as ⟨v3, hv3⟩
    simp_all [alloc.vec.Vec.deref]

end seedbed_python.parser
