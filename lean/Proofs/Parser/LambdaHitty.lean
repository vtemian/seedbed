import Proofs.Parser.KvInst
import Proofs.Parser.KwargsAlts
import Proofs.Parser.KwLoop
import Proofs.Parser.LambdaBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def MeansPair (l : View) (t : NameDefaultPair) (p : Spec.Node × Option Spec.Node) : Prop :=
  Means l t.arg p.1 ∧ MeansO l t.value p.2

def MeansPairs (l : View) (ts : List NameDefaultPair) (ps : List (Spec.Node × Option Spec.Node)) : Prop :=
  List.Forall₂ (MeansPair l) ts ps

def PairBound (n : Nat) (t : NameDefaultPair) : Prop :=
  t.arg.val < n ∧ ∀ k, t.value = some k → k.val < n

theorem MeansPairs.grow {l l' : View} {ts : List NameDefaultPair} {ps : List (Spec.Node × Option Spec.Node)}
    (h : MeansPairs l ts ps) (hs : l.Sub l') : MeansPairs l' ts ps :=
  List.Forall₂.imp (fun _ _ ⟨h1, h2⟩ => ⟨h1.grow hs, h2.grow hs⟩) h

theorem MeansPairs.nil (l : View) : MeansPairs l [] [] := List.Forall₂.nil

theorem MeansPairs.cons {l : View} {t : NameDefaultPair} {p : Spec.Node × Option Spec.Node}
    {ts : List NameDefaultPair} {ps : List (Spec.Node × Option Spec.Node)}
    (h : MeansPair l t p) (hs : MeansPairs l ts ps) : MeansPairs l (t :: ts) (p :: ps) :=
  List.Forall₂.cons h hs

theorem MeansPairs.append {l : View} {ts1 ts2 : List NameDefaultPair}
    {ps1 ps2 : List (Spec.Node × Option Spec.Node)} (h1 : MeansPairs l ts1 ps1) (h2 : MeansPairs l ts2 ps2) :
    MeansPairs l (ts1 ++ ts2) (ps1 ++ ps2) :=
  List.rel_append h1 h2

theorem MeansPairs.bound {l : View} {ts : List NameDefaultPair} {ps : List (Spec.Node × Option Spec.Node)}
    (h : MeansPairs l ts ps) : ∀ t ∈ ts, PairBound l.nodes.length t := by
  induction h with
  | nil => intro t ht; simp at ht
  | cons hp _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hm
    · exact ⟨Means.lt hp.1, hp.2.lt⟩
    · exact ih t hm

theorem MeansPairs.names {l : View} {ts : List NameDefaultPair} {ps : List (Spec.Node × Option Spec.Node)}
    (h : MeansPairs l ts ps) : MeansAll l (ts.map (fun t => t.arg)) (Spec.namesOf ps) := by
  induction h with
  | nil => exact MeansAll.nil _
  | cons hp _ ih =>
    simp only [List.map_cons, Spec.namesOf] at ih ⊢
    exact (MeansAll.single hp.1).append ih

theorem MeansOAll.cons {l : View} {o : Option tree.NodeId} {n : Option Spec.Node}
    {ids : List (Option tree.NodeId)} {vs : List (Option Spec.Node)} (h1 : MeansO l o n)
    (h2 : MeansOAll l ids vs) : MeansOAll l (o :: ids) (n :: vs) := by
  obtain ⟨k2, hk2⟩ := h2
  cases o with
  | none =>
    cases n with
    | none =>
      refine ⟨k2, fun K' hK' => ?_⟩
      rw [List.mapM_cons, hk2 K' hK']
      simp [Option.mapM]
    | some n => exact absurd h1 (by simp [MeansO])
  | some i =>
    cases n with
    | none => exact absurd h1 (by simp [MeansO])
    | some n =>
      obtain ⟨k1, hk1⟩ := h1
      refine ⟨max k1 k2, fun K' hK' => ?_⟩
      have e1 := meaning_le_gen (View.Sub.refl l) k1 K' (Nat.le_trans (Nat.le_max_left _ _) hK') _ _ hk1
      rw [List.mapM_cons, hk2 K' (Nat.le_trans (Nat.le_max_right _ _) hK')]
      simp [Option.mapM, e1]

theorem MeansPairs.values {l : View} {ts : List NameDefaultPair} {ps : List (Spec.Node × Option Spec.Node)}
    (h : MeansPairs l ts ps) : MeansOAll l (ts.map (fun t => t.value)) (ps.map (fun p => p.2)) := by
  induction h with
  | nil => exact MeansOAll.nil _
  | cons hp _ ih => exact MeansOAll.cons hp.2 ih

theorem MeansPairs.defaults {l : View} {ts : List NameDefaultPair} {ps : List (Spec.Node × Option Spec.Node)}
    (h : MeansPairs l ts ps) : MeansAll l (ts.filterMap (fun t => t.value)) (Spec.defaultsOf ps) := by
  induction h with
  | nil => exact MeansAll.nil _
  | @cons t p ts' ps' hp _ ih =>
    have h2 := hp.2
    simp only [Spec.defaultsOf] at ih ⊢
    cases hv : t.value with
    | none =>
      rw [hv] at h2
      cases hq : p.2 with
      | none => simpa [List.filterMap_cons, hv, hq] using ih
      | some q => rw [hq] at h2; exact absurd h2 (by simp [MeansO])
    | some i =>
      rw [hv] at h2
      cases hq : p.2 with
      | none => rw [hq] at h2; exact absurd h2 (by simp [MeansO])
      | some q =>
        rw [hq] at h2
        simp only [List.filterMap_cons, hv, hq]
        exact MeansAll.cons h2 ih

instance : Hitty NameDefaultPair where
  bound t n _ _ := PairBound n t
  shift := fun h _ => h
  mean t v l := ∃ a ov, v = .param a ov ∧ Means l t.arg a ∧ MeansO l t.value ov
  grow := fun ⟨a, ov, hv, h1, h2⟩ hs => ⟨a, ov, hv, h1.grow hs, h2.grow hs⟩

instance : Hitty SlashWithDefault where
  bound t n p e := ((∀ i ∈ t.plain_names.val, i.val < n) ∧
      ∀ pr ∈ t.names_with_defaults.val, PairBound n pr) ∧ slashSz t + p ≤ e
  shift := fun h hp => ⟨h.1, Nat.le_trans (Nat.add_le_add_left hp _) h.2⟩
  mean t v l := ∃ ps prs, v = .slashDefaults ps prs ∧ MeansAll l t.plain_names.val ps ∧
    MeansPairs l t.names_with_defaults.val prs
  grow := fun ⟨ps, prs, hv, h1, h2⟩ hs => ⟨ps, prs, hv, h1.grow hs, h2.grow hs⟩

instance : Hitty StarEtc where
  bound t n p e := (((∀ k, t.vararg = some k → k.val < n) ∧
      ∀ pr ∈ t.kwonlyargs.val, PairBound n pr) ∧ ∀ k, t.kwarg = some k → k.val < n) ∧ starSz t + p ≤ e
  shift := fun h hp => ⟨h.1, Nat.le_trans (Nat.add_le_add_left hp _) h.2⟩
  mean t v l := ∃ vo kwo ko, v = .starEtc vo kwo ko ∧ MeansO l t.vararg vo ∧
    MeansPairs l t.kwonlyargs.val kwo ∧ MeansO l t.kwarg ko
  grow := fun ⟨vo, kwo, ko, hv, h1, h2, h3⟩ hs => ⟨vo, kwo, ko, hv, h1.grow hs, h2.grow hs, h3.grow hs⟩

end seedbed_python.parser
