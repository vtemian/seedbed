import Proofs.CheckComplexMarks
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

def sl (lists : List tree.NodeId) (l : tree.NodeList) : List tree.NodeId :=
  (slice lists l.start.val l.len.val).getD []

def optIds : Option tree.NodeId → List tree.NodeId
  | none => []
  | some i => [i]

def kidsKind (lists : List tree.NodeId) : tree.NodeKind → List tree.NodeId
  | .Mod (.Module body _) => sl lists body
  | .Mod (.Interactive body) => sl lists body
  | .Stmt (.FunctionDef _ _ body _ _ _ _) => sl lists body
  | .Stmt (.AsyncFunctionDef _ _ body _ _ _ _) => sl lists body
  | .Stmt (.ClassDef _ _ _ body _ _) => sl lists body
  | .Stmt (.With _ body _) => sl lists body
  | .Stmt (.AsyncWith _ body _) => sl lists body
  | .Stmt (.For _ _ body orelse _) => sl lists body ++ sl lists orelse
  | .Stmt (.AsyncFor _ _ body orelse _) => sl lists body ++ sl lists orelse
  | .Stmt (.While _ body orelse) => sl lists body ++ sl lists orelse
  | .Stmt (.If _ body orelse) => sl lists body ++ sl lists orelse
  | .Stmt (.Match _ cases) => sl lists cases
  | .Stmt (.Try body handlers orelse finalbody) =>
    sl lists body ++ sl lists handlers ++ sl lists orelse ++ sl lists finalbody
  | .Stmt (.TryStar body handlers orelse finalbody) =>
    sl lists body ++ sl lists handlers ++ sl lists orelse ++ sl lists finalbody
  | .MatchCase c => c.pattern :: sl lists c.body
  | .ExceptHandler (.ExceptHandler _ _ body) => sl lists body
  | .Pattern (.MatchMapping _ patterns _) => sl lists patterns
  | .Pattern (.MatchClass _ patterns _ kwd) => sl lists patterns ++ sl lists kwd
  | .Pattern (.MatchSequence patterns) => sl lists patterns
  | .Pattern (.MatchOr patterns) => sl lists patterns
  | .Pattern (.MatchAs p _) => optIds p
  | _ => []

def kidsOf (v : View) (id : tree.NodeId) : List tree.NodeId :=
  match v.nodes[id.val]? with
  | none => []
  | some nd => kidsKind v.lists nd.kind

def selfBad (src : List Nat) : Spec.Node → Bool
  | .matchValue value _ => Spec.Check.sumBad src value
  | .matchMapping keys _ _ _ => keys.any (Spec.Check.sumBad src)
  | _ => false

def KH (v : View) (k : Nat) (c : tree.NodeId) : Prop := ∃ nc, meaning v k c = some nc

def KB (v : View) (src : List Nat) (k : Nat) (c : tree.NodeId) : Prop :=
  ∃ nc, meaning v k c = some nc ∧ Spec.Check.complexBad src nc = true

theorem mapM_step (v : View) (src : List Nat) (k : Nat) :
    ∀ (ids : List tree.NodeId) (ns : List Spec.Node), ids.mapM (meaning v k) = some ns →
    (∀ c ∈ ids, KH v k c) ∧
      (Spec.Check.complexBadList src ns = true ↔ ∃ c ∈ ids, KB v src k c)
  | [], ns, h => by
    simp at h
    subst h
    simp [Spec.Check.complexBadList]
  | a :: l, ns, h => by
    simp [List.mapM_cons, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨ih1, ih2⟩ := mapM_step v src k l bs hbs
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨b, hb⟩
      · exact ih1 c hc
    · simp only [Spec.Check.complexBadList, Bool.or_eq_true, ih2, List.mem_cons]
      constructor
      · rintro (h | ⟨c, hc, hk⟩)
        · exact ⟨a, Or.inl rfl, b, hb, h⟩
        · exact ⟨c, Or.inr hc, hk⟩
      · rintro ⟨c, rfl | hc, hk⟩
        · obtain ⟨nc, hnc, hbad⟩ := hk
          rw [hb] at hnc
          injection hnc with hnc
          subst hnc
          exact Or.inl hbad
        · exact Or.inr ⟨c, hc, hk⟩

theorem list_step (v : View) (src : List Nat) (k : Nat) (l : tree.NodeList)
    (ids : List tree.NodeId) (ns : List Spec.Node)
    (hs : slice v.lists l.start.val l.len.val = some ids)
    (hm : ids.mapM (meaning v k) = some ns) :
    (∀ c ∈ sl v.lists l, KH v k c) ∧
      (Spec.Check.complexBadList src ns = true ↔ ∃ c ∈ sl v.lists l, KB v src k c) := by
  unfold sl
  rw [hs]
  exact mapM_step v src k ids ns hm


macro "peel " h:ident : tactic =>
  `(tactic| (simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at $h:ident <;>
    (try casesm* (∃ _, _), (_ ∧ _)) <;> (try subst_vars)))

theorem kidsOf_of {v : View} {id : tree.NodeId} {nd : tree.Node}
    (hnd : v.nodes[id.val]? = some nd) : kidsOf v id = kidsKind v.lists nd.kind := by
  simp [kidsOf, hnd]

macro "fin" : tactic =>
  `(tactic| simp_all [kidsKind, optIds, selfBad, KB, KH, Spec.Check.complexBad, or_and_right, exists_or,
    forall_and, or_imp, or_assoc])

theorem step_all (v : View) (src : List Nat) (k : Nat) (id : tree.NodeId) (n : Spec.Node)
    (hm : meaning v (k + 1) id = some n) :
    (∀ c ∈ kidsOf v id, KH v k c) ∧
      (Spec.Check.complexBad src n = true ↔
        selfBad src n = true ∨ ∃ c ∈ kidsOf v id, KB v src k c) := by
  cases hnd : v.nodes[id.val]? with
  | none => simp [meaning, hnd] at hm
  | some nd =>
    simp only [meaning, hnd] at hm
    rw [kidsOf_of hnd]
    rcases nd with ⟨kind, range⟩
    simp only []
    cases kind with
    | Mod m =>
      cases m with
      | Module body ti =>
        peel hm
        have h1 := list_step v src k body _ _ (by assumption) (by assumption)
        fin
      | _ => simp at hm
    | Stmt s =>
      cases s with
      | FunctionDef nm a body d r tc tp =>
        peel hm
        have h1 := list_step v src k body _ _ (by assumption) (by assumption)
        fin
      | AsyncFunctionDef nm a body d r tc tp =>
        peel hm
        have h1 := list_step v src k body _ _ (by assumption) (by assumption)
        fin
      | ClassDef nm bs kw body d tp =>
        peel hm
        have h1 := list_step v src k body _ _ (by assumption) (by assumption)
        fin
      | With it body tc =>
        peel hm
        have h1 := list_step v src k body _ _ (by assumption) (by assumption)
        fin
      | AsyncWith it body tc =>
        peel hm
        have h1 := list_step v src k body _ _ (by assumption) (by assumption)
        fin
      | For t i body o tc =>
        peel hm
        have h1 := list_step v src k body _ _ (by assumption) (by assumption)
        have h2 := list_step v src k o _ _ (by assumption) (by assumption)
        fin
      | AsyncFor t i body o tc =>
        peel hm
        have h1 := list_step v src k body _ _ (by assumption) (by assumption)
        have h2 := list_step v src k o _ _ (by assumption) (by assumption)
        fin
      | While t body o =>
        peel hm
        have h1 := list_step v src k body _ _ (by assumption) (by assumption)
        have h2 := list_step v src k o _ _ (by assumption) (by assumption)
        fin
      | If t b o =>
        peel hm
        have h1 := list_step v src k b _ _ (by assumption) (by assumption)
        have h2 := list_step v src k o _ _ (by assumption) (by assumption)
        fin
      | Match sj cs =>
        peel hm
        have h1 := list_step v src k cs _ _ (by assumption) (by assumption)
        fin
      | Try b h o f =>
        peel hm
        have h1 := list_step v src k b _ _ (by assumption) (by assumption)
        have h2 := list_step v src k h _ _ (by assumption) (by assumption)
        have h3 := list_step v src k o _ _ (by assumption) (by assumption)
        have h4 := list_step v src k f _ _ (by assumption) (by assumption)
        fin
      | TryStar b h o f =>
        peel hm
        have h1 := list_step v src k b _ _ (by assumption) (by assumption)
        have h2 := list_step v src k h _ _ (by assumption) (by assumption)
        have h3 := list_step v src k o _ _ (by assumption) (by assumption)
        have h4 := list_step v src k f _ _ (by assumption) (by assumption)
        fin
      | _ =>
        peel hm
        fin
    | ExceptHandler eh =>
      cases eh with
      | ExceptHandler t nm body =>
        peel hm
        have h1 := list_step v src k body _ _ (by assumption) (by assumption)
        fin
    | MatchCase c =>
      peel hm
      have hp : KH v k c.pattern := ⟨_, by assumption⟩
      have h1 := list_step v src k c.body _ _ (by assumption) (by assumption)
      fin
    | Pattern p =>
      cases p with
      | MatchMapping ks ps r =>
        peel hm
        have h1 := list_step v src k ks _ _ (by assumption) (by assumption)
        have h2 := list_step v src k ps _ _ (by assumption) (by assumption)
        fin
      | MatchClass cl ps att kps =>
        peel hm
        have h1 := list_step v src k ps _ _ (by assumption) (by assumption)
        have h2 := list_step v src k kps _ _ (by assumption) (by assumption)
        fin
      | MatchSequence ps =>
        peel hm
        have h1 := list_step v src k ps _ _ (by assumption) (by assumption)
        fin
      | MatchOr ps =>
        peel hm
        have h1 := list_step v src k ps _ _ (by assumption) (by assumption)
        fin
      | MatchAs q nm =>
        cases q <;> (peel hm; fin)
      | _ =>
        peel hm
        fin
    | Expr e => cases e <;> (peel hm; fin)
    | TypeParam t => cases t <;> (peel hm; fin)
    | TypeIgnore t => peel hm
    | _ =>
      peel hm
      fin


def Self (v : View) (src : List Nat) (j : tree.NodeId) : Prop :=
  ∃ k n, meaning v k j = some n ∧ selfBad src n = true

def Rch (v : View) : tree.NodeId → tree.NodeId → Prop :=
  Relation.ReflTransGen (fun i j => j ∈ kidsOf v i)

theorem meaning_unique (v : View) {a b : Nat} {x : tree.NodeId} {p q : Spec.Node}
    (ha : meaning v a x = some p) (hb : meaning v b x = some q) : p = q := by
  rcases Nat.le_total a b with h | h
  · have := meaning_le_gen (View.Sub.refl v) a b h x p ha
    rw [hb] at this
    exact (Option.some.inj this).symm
  · have := meaning_le_gen (View.Sub.refl v) b a h x q hb
    rw [ha] at this
    exact Option.some.inj this

theorem rch_has (v : View) {id r : tree.NodeId} (h : Rch v id r) :
    ∀ k n, meaning v k id = some n → ∃ k' n', meaning v k' r = some n' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro k n hm; exact ⟨k, n, hm⟩
  | head hc _ ih =>
    intro k n hm
    cases k with
    | zero => simp [meaning] at hm
    | succ k0 =>
      obtain ⟨nc, hnc⟩ := (step_all v [] k0 _ n hm).1 _ hc
      exact ih k0 nc hnc

theorem bad_iff (v : View) (src : List Nat) :
    ∀ (k : Nat) (id : tree.NodeId) (n : Spec.Node), meaning v k id = some n →
      (Spec.Check.complexBad src n = true ↔ ∃ r, Rch v id r ∧ Self v src r) := by
  intro k
  induction k with
  | zero => intro id n hm; simp [meaning] at hm
  | succ k ih =>
    intro id n hm
    obtain ⟨hA, hB⟩ := step_all v src k id n hm
    constructor
    · intro hb
      rcases hB.1 hb with hs | ⟨c, hc, nc, hnc, hbad⟩
      · exact ⟨id, Relation.ReflTransGen.refl, k + 1, n, hm, hs⟩
      · obtain ⟨r, hr, hsr⟩ := (ih c nc hnc).1 hbad
        exact ⟨r, Relation.ReflTransGen.head hc hr, hsr⟩
    · rintro ⟨r, hr, hsr⟩
      apply hB.2
      cases hr using Relation.ReflTransGen.head_induction_on with
      | refl =>
        obtain ⟨k', n', hn', hs'⟩ := hsr
        rw [meaning_unique v hn' hm] at hs'
        exact Or.inl hs'
      | head hc hr' =>
        obtain ⟨nc, hnc⟩ := hA _ hc
        exact Or.inr ⟨_, hc, nc, hnc, (ih _ nc hnc).2 ⟨r, hr', hsr⟩⟩

end seedbed_python.checkpass
