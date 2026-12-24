import Spec.TypeScript.Full.CheckDialectRank

namespace Spec.TypeScript.Full

abbrev ChoiceAnswer (r : Rule) := Option (Alternative r × Span)
abbrev ChoiceRows (r : Rule) := List (Alternative r × Nat)

structure ChoiceGroup (r : Rule) where
  classifier : CheckEnv → Visit → ChoiceAnswer r
  phase : Initial.resultKind r = .check
  rows : ChoiceRows r
  unique : (rows.map Prod.fst).Nodup

namespace ChoiceGroup

variable {r : Rule} (g : ChoiceGroup r)

def row (x : Alternative r × Nat) : SyntaxCheck × Nat :=
  (SyntaxCheck.fromChoice g.classifier g.phase x.1, x.2)

def entries : RankedChecks := g.rows.map g.row

def Registered : Prop :=
  (g.rows.map Prod.snd).filterMap indexedCheck = g.entries

theorem registered_key (ok : g.Registered) {k : Alternative r} {p : Nat}
    (here : (k, p) ∈ g.rows) : checkAlternatives[p]? = some (r, k.val) := by
  have indexed : g.row (k, p) ∈ g.entries := List.mem_map.mpr ⟨_, here, rfl⟩
  unfold Registered at ok
  rw [← ok] at indexed
  unfold indexedCheck at indexed
  obtain ⟨j, _, found⟩ := List.mem_filterMap.mp indexed
  obtain ⟨c, atIndex, eq⟩ := Option.map_eq_some_iff.mp found
  have same : j = p := congrArg Prod.snd eq
  have entry : c = SyntaxCheck.fromChoice g.classifier g.phase k := congrArg Prod.fst eq
  subst j
  subst c
  rw [checkAlternatives, List.getElem?_map, atIndex]
  rfl

theorem independent
    (ignore : ∀ env v (x : Regex.Located),
      g.classifier {env with regexIssue := some x} v = g.classifier env v) :
    IgnoresRegex g.entries := by
  intro p mem env v x
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
  simp only [row, SyntaxCheck.fromChoice, ignore env v x]

variable {env : CheckEnv} {v : Visit}

private def emit (x : Alternative r × Nat) (answer : ChoiceAnswer r) : Best :=
  ((do
    let (found, s) ← answer
    guard (found == x.1)
    pure s) : Option Span).map (fun span => SyntaxIssue.mk r x.1 span x.2)

private theorem choose_none (x : Alternative r × Nat) (eq : g.classifier env v = none) :
    SyntaxCheck.issue env v (g.row x) = none := by
  change emit x (g.classifier env v) = none
  exact (congrArg (emit x) eq)

private theorem choose_hit (k : Alternative r) (s : Span) (p : Nat)
    (eq : g.classifier env v = some (k, s)) :
    SyntaxCheck.issue env v (g.row (k, p)) = some ⟨r, k, s, p⟩ := by
  change emit (k, p) (g.classifier env v) = _
  rw [eq]
  change ((do
    guard (k == k)
    pure s) : Option Span).map (fun span => SyntaxIssue.mk r k span p) = _
  rw [beq_self_eq_true] <;> rfl

private theorem choose_other {k : Alternative r} {s : Span} {x : Alternative r × Nat}
    (eq : g.classifier env v = some (k, s)) (ne : k ≠ x.1) :
    SyntaxCheck.issue env v (g.row x) = none := by
  change emit x (g.classifier env v) = _
  rw [eq]
  change ((do
    guard (k == x.1)
    pure s) : Option Span).map (fun span => SyntaxIssue.mk r x.1 span x.2) = _
  rw [beq_eq_false_iff_ne.mpr ne] <;> rfl

private theorem skip (xs : ChoiceRows r)
    (off : ∀ x ∈ xs, SyntaxCheck.issue env v (g.row x) = none) :
    (xs.map g.row).filterMap (SyntaxCheck.issue env v) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.filterMap_cons, off x (.head _)]
    exact ih fun y mem => off y (.tail _ mem)

theorem no_candidates (eq : g.classifier env v = none) :
    g.entries.filterMap (SyntaxCheck.issue env v) = [] :=
  g.skip _ fun x _ => g.choose_none x eq

private theorem select_rows (xs : ChoiceRows r) (unique : (xs.map Prod.fst).Nodup)
    {k : Alternative r} {s : Span} {p : Nat}
    (eq : g.classifier env v = some (k, s)) (member : (k, p) ∈ xs) :
    (xs.map g.row).filterMap (SyntaxCheck.issue env v) = [⟨r, k, s, p⟩] := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rw [List.map_cons, List.filterMap_cons]
    rcases List.mem_cons.mp member with rfl | later
    · rw [g.choose_hit _ _ _ eq]
      have rest := g.skip (env := env) (v := v) xs fun y mem =>
        g.choose_other (x := y) eq fun same => unique.1 (List.mem_map.mpr ⟨y, mem, same.symm⟩)
      rw [rest]
    · have ne : k ≠ x.1 := fun same =>
        unique.1 (List.mem_map.mpr ⟨(k, p), later, same⟩)
      rw [g.choose_other (x := x) eq ne]
      exact ih unique.2 later

theorem one_candidate {k : Alternative r} {s : Span} {p : Nat}
    (eq : g.classifier env v = some (k, s)) (member : (k, p) ∈ g.rows) :
    g.entries.filterMap (SyntaxCheck.issue env v) = [⟨r, k, s, p⟩] :=
  g.select_rows _ g.unique eq member

end ChoiceGroup

end Spec.TypeScript.Full
