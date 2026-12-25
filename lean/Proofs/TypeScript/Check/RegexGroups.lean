import Proofs.TypeScript.Check.RegexQuantifier
import Proofs.TypeScript.Check.RegexRanges
import Spec.TypeScript.Regex.Groups
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.groups

open Spec.TypeScript
open view log context hex «name» ranges

theorem letters_inj {a b : List U32} (h : letters a = letters b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => simp [letters] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [letters] at h
    | cons y ys =>
      simp only [letters, List.map_cons, List.cons.injEq] at h
      rw [UScalar.eq_of_val_eq h.1, ih h.2]

theorem letters_length (a : List U32) : (letters a).length = a.length := List.length_map _

theorem same_letters_loop_spec (a b : Slice U32) (even : a.val.length = b.val.length) (fuel : Nat) :
    ∀ i : Usize, a.val.length - i.val ≤ fuel → i.val ≤ a.val.length →
      same_letters_loop a b i ⦃ r => r = (letters (a.val.drop i.val) == letters (b.val.drop i.val)) ⦄ := by
  have room := a.property
  induction fuel with
  | zero =>
    intro i few low
    rw [same_letters_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac), List.drop_of_length_le (by scalar_tac),
      List.drop_of_length_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
  | succ fuel ih =>
    intro i few low
    rw [same_letters_loop.eq_def]
    dsimp only
    by_cases inside : i.val < a.val.length
    case neg =>
      rw [ite_eq_right (by scalar_tac), List.drop_of_length_le (by scalar_tac),
        List.drop_of_length_le (by scalar_tac)]
      exact (WP.spec_ok _).mpr rfl
    rw [ite_eq_left (by scalar_tac)]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    rw [List.drop_eq_getElem_cons inside,
      List.drop_eq_getElem_cons (show i.val < b.val.length by scalar_tac), ← hx, ← hy]
    by_cases same : x = y
    · subst same
      rw [ite_eq_right (by simp)]
      step as ⟨n, hn⟩
      rw [← hn]
      apply WP.spec_mono (ih n (by scalar_tac) (by scalar_tac))
      rintro _ rfl
      simp [letters]
    · rw [ite_eq_left (bne_iff_ne.mpr same), WP.spec_ok]
      symm
      rw [beq_eq_false_iff_ne]
      intro h
      simp only [letters, List.map_cons, List.cons.injEq] at h
      exact same (UScalar.eq_of_val_eq h.1)

theorem same_letters_spec (a b : Slice U32) :
    same_letters a b ⦃ r => r = (letters a.val == letters b.val) ⦄ := by
  unfold same_letters
  dsimp only
  by_cases even : a.val.length = b.val.length
  · rw [ite_eq_right (by simp; scalar_tac)]
    exact same_letters_loop_spec a b even _ 0#usize (Nat.le_refl _) (Nat.zero_le _)
  · rw [ite_eq_left (by simp; scalar_tac), WP.spec_ok]
    symm
    rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg List.length h
    rw [letters_length, letters_length] at this
    exact even this

abbrev spell (xs : alloc.vec.Vec U32) : Regex.Name := letters xs.val

theorem spelled_ (xs : alloc.vec.Vec U32) :
    letters (alloc.vec.Vec.deref xs).val = spell xs := by
  simp [spell, alloc.vec.Vec.deref]

def shownAt (g : Groups) : List Regex.Name :=
  (g.visible.val.take g.shown.val).map fun i => (g.names.val.map spell).getD i.val []

def Nested (w : List Regex.Name) : List Frame → List Regex.Frame → Nat → Prop
  | [], [], base => base = 0
  | f :: fs, r :: rs, base => f.base.val ≤ base ∧ r.scope = ((w.take base).drop f.base.val).reverse ∧
      r.quantifiable = f.quantifiable ∧ Nested w fs rs f.base.val
  | _, _, _ => False

theorem Nested.keep {w w' : List Regex.Name} : ∀ {fs rs base}, w.take base = w'.take base →
    Nested w fs rs base → Nested w' fs rs base
  | [], [], _, _, h => h
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | f :: fs, r :: rs, base, same, h => by
    refine ⟨h.1, by rw [← same]; exact h.2.1, h.2.2.1, Nested.keep ?_ h.2.2.2⟩
    have := congrArg (List.take f.base.val) same
    rwa [List.take_take, List.take_take, Nat.min_eq_left h.1] at this

theorem Nested.shows {w : List Regex.Name} (n : Regex.Name) : ∀ {fs rs base}, Nested w fs rs base →
    (n ∈ w.take base ↔ ∃ r ∈ rs, n ∈ r.scope)
  | [], [], base, h => by
    have : base = 0 := h
    subst this
    simp
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | f :: fs, r :: rs, base, h => by
    have split_ := List.take_append_drop f.base.val (w.take base)
    rw [List.take_take, Nat.min_eq_left h.1] at split_
    rw [← split_, List.mem_append, h.2.2.2.shows n]
    simp only [List.mem_cons, exists_eq_or_imp, h.2.1, List.mem_reverse]
    exact or_comm

def IndexReference.spec (r : IndexReference) : Regex.Reference Nat :=
  ⟨r.index.val, r.start.val, r.stop.val⟩

def NameReference.spec (r : NameReference) : Regex.Reference Regex.Name :=
  ⟨spell r.letters, r.start.val, r.stop.val⟩

structure Models (g : Groups) (p : Regex.Groups) (pos : Nat) : Prop where
  count : g.count.val = p.count
  names : g.names.val.map spell = p.names.reverse
  named : g.named.val.map NameReference.spec = p.named.reverse
  decimal : g.decimal.val.map IndexReference.spec = p.decimal.reverse
  shown : g.shown.val ≤ g.visible.val.length
  base : g.base.val ≤ g.shown.val
  live : g.live.val ≤ g.frames.val.length
  known : ∀ i ∈ g.visible.val.take g.shown.val, i.val < g.names.val.length
  scope : p.scope = ((shownAt g).drop g.base.val).reverse
  nested : Nested (shownAt g) (g.frames.val.take g.live.val).reverse p.stack g.base.val
  counted : g.count.val ≤ pos
  spelled : g.names.val.length ≤ pos
  listed : g.visible.val.length ≤ pos
  framed : g.frames.val.length ≤ pos
  quoted : g.named.val.length ≤ pos
  indexed : g.decimal.val.length ≤ pos

theorem Models.later {g : Groups} {p : Regex.Groups} {a b : Nat} (h : Models g p a) (le_ : a ≤ b) :
    Models g p b :=
  { h with
    counted := Nat.le_trans h.counted le_
    spelled := Nat.le_trans h.spelled le_
    listed := Nat.le_trans h.listed le_
    framed := Nat.le_trans h.framed le_
    quoted := Nat.le_trans h.quoted le_
    indexed := Nat.le_trans h.indexed le_ }

theorem shown_length {g : Groups} (h : g.shown.val ≤ g.visible.val.length) :
    (shownAt g).length = g.shown.val := by
  rw [shownAt, List.length_map, List.length_take, Nat.min_eq_left h]

theorem no_groups_spec : no_groups ⦃ g => Models g {} 0 ⦄ := by
  unfold no_groups
  rw [WP.spec_ok]
  refine ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_, rfl, rfl,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  intro i h
  exact absurd h (by simp)

theorem depth_eq {w : List Regex.Name} : ∀ {fs rs base}, Nested w fs rs base → fs.length = rs.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, _, h => congrArg (· + 1) (depth_eq h.2.2.2)

theorem open_count_spec {g : Groups} {p : Regex.Groups} {pos : Nat} (h : Models g p pos) :
    open_count g ⦃ r => r.val = p.stack.length ⦄ := by
  unfold open_count
  rw [WP.spec_ok, ← depth_eq h.nested, List.length_reverse, List.length_take,
    Nat.min_eq_left h.live]

theorem shown_less (g : Groups) (low : g.base.val ≤ g.shown.val) :
    shownAt { g with shown := g.base } = (shownAt g).take g.base.val := by
  unfold shownAt
  dsimp only
  rw [← List.map_take, List.take_take, Nat.min_eq_left low]

theorem branch_spec {g : Groups} {p : Regex.Groups} {pos : Nat} (h : Models g p pos) :
    branch g ⦃ r => Models r p.branch pos ⦄ := by
  unfold branch
  rw [WP.spec_ok]
  have less := shown_less g h.base
  refine { h with
    shown := Nat.le_trans h.base h.shown
    base := Nat.le_refl _
    known := ?_
    scope := ?_
    nested := ?_ }
  · intro i hi
    exact h.known i ((List.take_sublist_take_left h.base).mem hi)
  · rw [less]
    dsimp only
    rw [List.drop_of_length_le (List.length_take_le _ _)]
    rfl
  · rw [less]
    refine Nested.keep ?_ h.nested
    rw [List.take_take, Nat.min_self]

theorem frame_write {g : Groups} (f : Frame) (live : g.live.val ≤ g.frames.val.length)
    (room : g.frames.val.length < Usize.max) :
    (if g.live < alloc.vec.Vec.len g.frames then do
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Frame)
          g.frames g.live
        ok (back f)
      else alloc.vec.Vec.push g.frames f) ⦃ r =>
        r.val.take (g.live.val + 1) = g.frames.val.take g.live.val ++ [f] ∧
          g.live.val + 1 ≤ r.val.length ∧ r.val.length ≤ g.frames.val.length + 1 ⦄ := by
  by_cases reuse : g.live.val < g.frames.val.length
  · rw [ite_eq_left (by scalar_tac), alloc.vec.Vec.index_mut_slice_index]
    step as ⟨old, back, h1, h2⟩
    rw [h2, alloc.vec.Vec.set_val_eq, List.length_set]
    refine ⟨?_, reuse, Nat.le_succ _⟩
    rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact reuse),
      List.take_set_of_le (Nat.le_refl _), List.getElem_set_self]
  · rw [ite_eq_right (by scalar_tac)]
    have full : g.live.val = g.frames.val.length := by scalar_tac
    step as ⟨r, hr⟩
    have long : r.val.length = g.live.val + 1 := by
      rw [hr, List.length_append, full]
      rfl
    refine ⟨?_, Nat.le_of_eq long.symm, by rw [long, full]⟩
    rw [← long, List.take_length, hr, full, List.take_length]

theorem enter_spec {g : Groups} {p : Regex.Groups} {pos next : Nat} (h : Models g p pos)
    (far : pos ≤ next) (more : g.frames.val.length + 1 ≤ next) (low : next < Usize.max)
    (quantifiable : Bool) :
    enter g quantifiable ⦃ r => Models r (p.enter quantifiable) next ⦄ := by
  have framed := h.framed
  have live := h.live
  unfold enter
  dsimp only
  apply WP.spec_bind (frame_write ⟨g.base, quantifiable⟩ live (by scalar_tac))
  rintro fs ⟨h1, h2, h3⟩
  step as ⟨n, hn⟩
  have length_ := shown_length h.shown
  refine { h.later far with
    base := Nat.le_refl _
    live := by dsimp only; scalar_tac
    scope := ?_
    nested := ?_
    framed := by dsimp only; scalar_tac }
  · dsimp only
    change [] = ((shownAt g).drop g.shown.val).reverse
    rw [List.drop_of_length_le (Nat.le_of_eq length_)]
    rfl
  · dsimp only
    change Nested (shownAt g) _ _ g.shown.val
    rw [hn, h1, List.reverse_append]
    refine ⟨h.base, ?_, rfl, h.nested⟩
    dsimp only
    rw [← length_, List.take_length]
    exact h.scope

theorem leave_spec {g : Groups} {p : Regex.Groups} {pos : Nat} (h : Models g p pos) :
    leave g ⦃ o r => match p.leave with
      | none => o = none ∧ r = g
      | some (q, b) => o = some b ∧ Models r q pos ⦄ := by
  have live := h.live
  unfold leave
  by_cases empty_ : g.live = 0#usize
  · rw [ite_eq_left empty_]
    have nested := h.nested
    rw [show g.live.val = 0 by rw [empty_]; rfl, List.take_zero, List.reverse_nil] at nested
    have none_ : p.stack = [] := by
      cases stack : p.stack with
      | nil => rfl
      | cons r rs =>
        rw [stack] at nested
        exact nested.elim
    have off : p.leave = none := by
      unfold Regex.Groups.leave
      rw [none_]
    rw [off]
    exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  · rw [ite_eq_right empty_]
    have positive : 0 < g.live.val := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨f, hf⟩
    have nested := h.nested
    have top_ : (g.frames.val.take g.live.val).reverse = f :: (g.frames.val.take i.val).reverse := by
      rw [show g.live.val = i.val + 1 by scalar_tac,
        List.take_succ_eq_append_getElem (by scalar_tac), List.reverse_append, hf]
      rfl
    rw [top_] at nested
    cases stack : p.stack with
    | nil =>
      rw [stack] at nested
      exact nested.elim
    | cons r rs =>
      rw [stack] at nested
      obtain ⟨n1, n2, n3, n4⟩ := nested
      have on : p.leave = some ({p with scope := r.scope, stack := rs}, r.quantifiable) := by
        unfold Regex.Groups.leave
        rw [stack]
        rfl
      rw [on]
      have less := shown_less g h.base
      refine ⟨congrArg some n3.symm, { h with
        shown := Nat.le_trans h.base h.shown
        base := n1
        live := by dsimp only; scalar_tac
        known := ?_
        scope := ?_
        nested := ?_ }⟩
      · intro k hk
        exact h.known k ((List.take_sublist_take_left h.base).mem hk)
      · dsimp only
        change r.scope = ((shownAt { g with shown := g.base }).drop f.base.val).reverse
        rw [less]
        exact n2
      · dsimp only
        change Nested (shownAt { g with shown := g.base }) _ _ _
        rw [less]
        refine Nested.keep ?_ n4
        rw [List.take_take, Nat.min_eq_left n1]

theorem is_visible_loop_spec (g : Groups) (word : Slice U32)
    (shown : g.shown.val ≤ g.visible.val.length)
    (known : ∀ i ∈ g.visible.val.take g.shown.val, i.val < g.names.val.length) (fuel : Nat) :
    ∀ i : Usize, g.shown.val - i.val ≤ fuel →
      is_visible_loop g word i ⦃ r => r = ((shownAt g).drop i.val).contains (letters word.val) ⦄ := by
  have length_ := shown_length shown
  have done : ∀ i : Usize, ¬ i.val < g.shown.val →
      is_visible_loop g word i ⦃ r => r = ((shownAt g).drop i.val).contains (letters word.val) ⦄ := by
    intro i far
    rw [is_visible_loop.eq_def, ite_eq_right (by scalar_tac),
      List.drop_of_length_le (by rw [length_]; exact Nat.le_of_not_lt far)]
    exact (WP.spec_ok _).mpr rfl
  induction fuel with
  | zero => exact fun i few => done i (by scalar_tac)
  | succ fuel ih =>
    intro i few
    by_cases inside : i.val < g.shown.val
    case neg => exact done i inside
    rw [is_visible_loop.eq_def, ite_eq_left (by scalar_tac)]
    step as ⟨k, hk⟩
    have low : k.val < g.names.val.length := by
      apply known
      rw [hk, List.mem_take_iff_getElem]
      exact ⟨i.val, by scalar_tac, rfl⟩
    step as ⟨xs, hxs⟩
    step with same_letters_spec as ⟨b, hb⟩
    have head : (shownAt g).drop i.val = spell xs :: (shownAt g).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [length_]; exact inside)]
      congr 1
      simp only [shownAt, List.getElem_map, List.getElem_take]
      rw [← hk, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact low), List.getElem_map,
        ← hxs]
    rw [head, List.contains_cons]
    have flip : (letters word.val == spell xs) = b := by
      rw [hb, Bool.beq_comm, spelled_]
    rw [flip]
    cases b with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      step as ⟨n, hn⟩
      rw [← hn]
      exact ih n (by scalar_tac)

theorem is_visible_spec {g : Groups} {p : Regex.Groups} {pos : Nat} (h : Models g p pos)
    (word : Slice U32) :
    is_visible g word ⦃ r => r = (p.scope.contains (letters word.val) ||
      p.stack.any (·.scope.contains (letters word.val))) ⦄ := by
  unfold is_visible
  apply WP.spec_mono (is_visible_loop_spec g word h.shown h.known _ 0#usize (Nat.le_refl _))
  rintro _ rfl
  rw [Bool.eq_iff_iff]
  have split_ := List.take_append_drop g.base.val (shownAt g)
  have shows := h.nested.shows (letters word.val)
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true]
  rw [h.scope, List.mem_reverse]
  change letters word.val ∈ shownAt g ↔ _
  rw [← split_, List.mem_append, shows, split_]
  exact or_comm

theorem is_declared_loop_spec (names : Slice (alloc.vec.Vec U32)) (word : Slice U32) (fuel : Nat) :
    ∀ i : Usize, names.val.length - i.val ≤ fuel →
      is_declared_loop names word i ⦃ r =>
        r = ((names.val.drop i.val).map spell).contains (letters word.val) ⦄ := by
  have done : ∀ i : Usize, ¬ i.val < names.val.length →
      is_declared_loop names word i ⦃ r =>
        r = ((names.val.drop i.val).map spell).contains (letters word.val) ⦄ := by
    intro i far
    rw [is_declared_loop.eq_def]
    dsimp only
    rw [ite_eq_right (by scalar_tac), List.drop_of_length_le (Nat.le_of_not_lt far)]
    exact (WP.spec_ok _).mpr rfl
  induction fuel with
  | zero => exact fun i few => done i (by scalar_tac)
  | succ fuel ih =>
    intro i few
    by_cases inside : i.val < names.val.length
    case neg => exact done i inside
    rw [is_declared_loop.eq_def]
    dsimp only
    rw [ite_eq_left (by scalar_tac)]
    step as ⟨xs, hxs⟩
    step with same_letters_spec as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons inside, ← hxs, List.map_cons, List.contains_cons]
    have flip : (letters word.val == spell xs) = b := by
      rw [hb, Bool.beq_comm, spelled_]
    rw [flip]
    cases b with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      step as ⟨n, hn⟩
      rw [← hn]
      exact ih n (by scalar_tac)

theorem index_write {g : Groups} (k : Usize) (shown : g.shown.val ≤ g.visible.val.length)
    (room : g.visible.val.length < Usize.max) :
    (if g.shown < alloc.vec.Vec.len g.visible then do
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize)
          g.visible g.shown
        ok (back k)
      else alloc.vec.Vec.push g.visible k) ⦃ r =>
        r.val.take (g.shown.val + 1) = g.visible.val.take g.shown.val ++ [k] ∧
          g.shown.val + 1 ≤ r.val.length ∧ r.val.length ≤ g.visible.val.length + 1 ⦄ := by
  by_cases reuse : g.shown.val < g.visible.val.length
  · rw [ite_eq_left (by scalar_tac), alloc.vec.Vec.index_mut_slice_index]
    step as ⟨old, back, h1, h2⟩
    rw [h2, alloc.vec.Vec.set_val_eq, List.length_set]
    refine ⟨?_, reuse, Nat.le_succ _⟩
    rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact reuse),
      List.take_set_of_le (Nat.le_refl _), List.getElem_set_self]
  · rw [ite_eq_right (by scalar_tac)]
    have full : g.shown.val = g.visible.val.length := by scalar_tac
    step as ⟨r, hr⟩
    have long : r.val.length = g.shown.val + 1 := by
      rw [hr, List.length_append, full]
      rfl
    refine ⟨?_, Nat.le_of_eq long.symm, by rw [long, full]⟩
    rw [← long, List.take_length, hr, full, List.take_length]

theorem declare_spec {g : Groups} {p : Regex.Groups} {pos : Nat} (h : Models g p pos)
    (low : pos < Usize.max) (more : g.names.val.length + 1 ≤ pos)
    (wider : g.visible.val.length + 1 ≤ pos) (word : alloc.vec.Vec U32) :
    declare g word ⦃ r => r.frames = g.frames ∧ Models r
      {p with names := spell word :: p.names, scope := spell word :: p.scope} pos ⦄ := by
  have spelled := h.spelled
  have listed := h.listed
  have shown := h.shown
  have base := h.base
  unfold declare
  dsimp only
  apply WP.spec_bind (index_write (alloc.vec.Vec.len g.names) shown (by scalar_tac))
  rintro vs ⟨h1, h2, h3⟩
  step as ⟨n, hn⟩
  step as ⟨ws, hws⟩
  have length_ := shown_length h.shown
  have known : ∀ i ∈ vs.val.take n.val, i.val < ws.val.length := by
    intro i hi
    rw [hn, h1, List.mem_append, List.mem_singleton] at hi
    rw [hws, List.length_append]
    rcases hi with hi | rfl
    · exact Nat.lt_succ_of_lt (h.known i hi)
    · simp
  have grown : shownAt { g with names := ws, visible := vs, shown := n } =
      shownAt g ++ [spell word] := by
    unfold shownAt
    dsimp only
    rw [hn, h1, List.map_append, hws, List.map_append]
    congr 1
    · apply List.map_congr_left
      intro i hi
      exact List.getD_append _ _ _ _ (by rw [List.length_map]; exact h.known i hi)
    · simp only [List.map_cons, List.map_nil, alloc.vec.Vec.len_val]
      rw [List.getD_append_right _ _ _ _ (by simp)]
      simp
  refine { h with
    names := ?_
    shown := by dsimp only; scalar_tac
    base := by dsimp only; scalar_tac
    known := known
    scope := ?_
    nested := ?_
    spelled := by dsimp only; rw [hws, List.length_append, List.length_singleton]; scalar_tac
    listed := by dsimp only; scalar_tac }
  · dsimp only
    rw [hws, List.map_append, h.names, List.reverse_cons]
    rfl
  · rw [grown]
    dsimp only
    rw [List.drop_append_of_le_length (by rw [length_]; exact base), List.reverse_append, h.scope]
    rfl
  · rw [grown]
    refine Nested.keep ?_ h.nested
    rw [List.take_append_of_le_length (by rw [length_]; exact base)]

end seedbed_typescript.check.regex.groups
