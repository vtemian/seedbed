import Proofs.TypeScript.Check.RegexFlags
import Spec.TypeScript.Regex.Name
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.regex.name

open Spec.TypeScript
open view log context hex

theorem slice_done (v : Regex.View) {i j : Nat} (h : j ≤ i) : v.slice i j = [] := by
  simp [Regex.View.slice, Array.extract_empty_of_stop_le_start h]

theorem slice_step (v : Regex.View) {i j : Nat} (h : i < j) (fits : j ≤ v.size) :
    v.slice i j = v.code i :: v.slice (i + 1) j := by
  have inside : i < v.units.size := Nat.lt_of_lt_of_le h fits
  have bound : j ≤ v.units.size := fits
  unfold Regex.View.slice Regex.View.code
  simp only [Array.toList_extract, List.extract_eq_take_drop]
  rw [List.drop_eq_getElem_cons (by simpa using inside)]
  rw [show j - i = (j - (i + 1)) + 1 by scalar_tac, List.take_succ_cons, List.map_cons]
  simp [Array.getElem?_eq_getElem inside]

def letters (xs : List U32) : List Nat := xs.map (·.val)

theorem copy_loop_spec {v : View} (fits : v.Fits) (stop : Usize) (low : stop.val ≤ v.spec.size)
    (fuel : Nat) : ∀ (xs : alloc.vec.Vec U32) (pos : Usize), stop.val - pos.val = fuel →
      xs.val.length ≤ pos.val →
      copy_loop v stop xs pos ⦃ r => letters r.val = letters xs.val ++ v.spec.slice pos.val stop.val ∧
        r.val.length = xs.val.length + (stop.val - pos.val) ⦄ := by
  have room := fits.size
  rw [v.spec_size] at low
  induction fuel with
  | zero =>
    intro xs pos done _
    rw [copy_loop.eq_def, ite_eq_right (by scalar_tac), slice_done _ (by scalar_tac), WP.spec_ok]
    exact ⟨by simp, by scalar_tac⟩
  | succ fuel ih =>
    intro xs pos more few
    rw [copy_loop.eq_def, ite_eq_left (by scalar_tac),
      slice_step _ (by scalar_tac) (by rw [v.spec_size]; exact low)]
    step as ⟨c, hc⟩
    step as ⟨ys, hy⟩
    step as ⟨next, hn⟩
    apply WP.spec_mono (ih ys next (by scalar_tac) (by rw [hy]; simp; scalar_tac))
    rintro r ⟨h1, h2⟩
    rw [h1, h2, hy, hn, ← hc]
    refine ⟨by simp [letters], ?_⟩
    rw [List.length_append, List.length_singleton]
    scalar_tac

def escapedAt (v : Regex.View) (pos : Nat) : Option HexRun :=
  if v.code pos = 92 ∧ v.code (pos + 1) = 117 then
    if v.code (pos + 2) = 123 then
      let r := v.hexRun (pos + 3) 0 (v.size - (pos + 3))
      if identifierPartCode r.value = true then some r else none
    else
      let r := v.hexRun (pos + 2) 0 4
      if r.next = pos + 6 ∧ identifierPartCode r.value = true then some r else none
  else none

theorem escaped_spec {v : View} (fits : v.Fits) (pos : Usize) :
    escaped v pos ⦃ r => r.map (fun p => HexRun.mk p.value.val p.next.val) =
      escapedAt v.spec pos.val ⦄ := by
  have room := fits.size
  have size := v.spec_size
  unfold escaped escapedAt
  step as ⟨a, ha⟩
  rw [← ha]
  by_cases slash : a = 92#u32
  case neg =>
    rw [ite_eq_left (bne_iff_ne.mpr slash), ite_eq_right (fun h => slash (UScalar.eq_of_val_eq h.1))]
    exact (WP.spec_ok _).mpr rfl
  subst slash
  have inside := code_at ha (by decide)
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨b, hb⟩
  rw [← hb]
  by_cases letter : b = 117#u32
  case neg =>
    rw [ite_eq_left (bne_iff_ne.mpr letter), ite_eq_right (fun h => letter (UScalar.eq_of_val_eq h.2))]
    exact (WP.spec_ok _).mpr rfl
  subst letter
  have inside := code_at hb (by decide)
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left ⟨rfl, rfl⟩]
  step as ⟨c, hc⟩
  rw [← hc]
  by_cases brace : c = 123#u32
  · subst brace
    have inside := code_at hc (by decide)
    simp only [↓reduceIte]
    step as ⟨start, hs⟩
    step as ⟨left, hl⟩
    step as ⟨run, found, _⟩
    rw [hl, hs] at found
    rw [ite_eq_left (show (123#u32).val = 123 from rfl), found]
    step with scanner.identifier.is_identifier_part_spec as ⟨part, h⟩
    rw [← h]
    cases part <;> exact (WP.spec_ok _).mpr rfl
  · simp only [brace, ↓reduceIte]
    rw [ite_eq_right (show ¬ c.val = 123 from fun h => brace (UScalar.eq_of_val_eq h))]
    step as ⟨start, hs⟩
    step as ⟨run, found, _⟩
    rw [hs] at found
    have bound := (v.spec.hexRun_bounds (pos.val + 2) 0 4).1
    rw [found] at bound ⊢
    dsimp only at bound ⊢
    step as ⟨width, hw⟩
    by_cases six : width = 6#usize
    case neg =>
      rw [ite_eq_left (bne_iff_ne.mpr six), ite_eq_right (fun h => by scalar_tac)]
      exact (WP.spec_ok _).mpr rfl
    subst six
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have at_ : run.next.val = pos.val + 6 := by scalar_tac
    step with scanner.identifier.is_identifier_part_spec as ⟨part, h⟩
    rw [← h]
    cases part <;> simp [at_]

def writtenAt (v : Regex.View) (pos : Nat) (r : HexRun) : Regex.Read (List Nat) :=
  if v.code (pos + 2) = 123 then
    if v.code r.next = 125 then ⟨[r.value], r.next + 1, []⟩
    else ⟨v.slice pos r.next, r.next, [⟨close v r.next, r.next, r.next⟩]⟩
  else ⟨[r.value], r.next, []⟩

theorem part_generates (v : Regex.View) (pos : Nat) (plain : v.point pos = 92 ↔ v.code pos = 92) :
    Regex.namePart v pos =
      if identifierPartCode (v.point pos) = true then some ⟨[v.point pos], pos + v.width pos, []⟩
      else (escapedAt v pos).map (writtenAt v pos) := by
  unfold Regex.namePart escapedAt writtenAt close
  by_cases part : identifierPartCode (v.point pos) = true
  · simp [part]
  simp only [part, Bool.false_eq_true, ↓reduceIte, guard, Option.pure_def, Option.bind_eq_bind]
  by_cases head : v.code pos = 92 ∧ v.code (pos + 1) = 117
  case neg =>
    have off : (v.point pos == 92 && v.code (pos + 1) == 117) = false := by
      rw [Bool.eq_false_iff]
      simpa [plain] using head
    simp [off, head]
  have on : (v.point pos == 92 && v.code (pos + 1) == 117) = true := by
    simpa [plain] using head
  simp only [head, and_self, ↓reduceIte]
  have same := plain.mpr head.1
  by_cases brace : v.code (pos + 2) = 123
  · simp only [brace, beq_self_eq_true, ↓reduceIte, Bool.true_or, Option.bind_some]
    generalize v.hexRun (pos + 3) 0 (v.size - (pos + 3)) = r
    by_cases ok : identifierPartCode r.value = true
    · by_cases closed : v.code r.next = 125 <;> simp [ok, closed, same]
    · simp [ok, same]
  · have off : (v.code (pos + 2) == 123) = false := beq_eq_false_iff_ne.mpr brace
    simp only [off, brace, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    generalize v.hexRun (pos + 2) 0 4 = r
    by_cases four : r.next = pos + 6
    · by_cases ok : identifierPartCode r.value = true <;> simp [ok, four, same]
    · simp [four, same]

theorem written_spec {v : View} (fits : v.Fits) (pos : Usize) (run : Point)
    (ahead_ : pos.val + 2 ≤ run.next.val) (low : run.next.val ≤ v.spec.size)
    (xs : alloc.vec.Vec U32) (few : xs.val.length ≤ pos.val)
    {log : Log} {s : Seen} (t : Tracks log s) :
    written v pos run xs log ⦃ next ys after =>
      letters ys.val = letters xs.val ++
        (writtenAt v.spec pos.val ⟨run.value.val, run.next.val⟩).value ∧
      ys.val.length ≤ next.val ∧ pos.val < next.val ∧ next.val ≤ v.spec.size ∧
      Done v s (writtenAt v.spec pos.val ⟨run.value.val, run.next.val⟩).next
        (writtenAt v.spec pos.val ⟨run.value.val, run.next.val⟩).issues next after ⦄ := by
  have room := fits.size
  have size := v.spec_size
  unfold written writtenAt
  step as ⟨a, ha⟩
  rw [← ha]
  by_cases brace : a = 123#u32
  case neg =>
    rw [ite_eq_left (bne_iff_ne.mpr brace),
      ite_eq_right (show ¬ a.val = 123 from fun h => brace (UScalar.eq_of_val_eq h))]
    step as ⟨ys, hy⟩
    rw [hy]
    exact ⟨by simp [letters], by simp; scalar_tac, by scalar_tac, low, rfl, t⟩
  subst brace
  rw [ite_eq_left (show (123#u32).val = 123 from rfl)]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step as ⟨b, hb⟩
  rw [← hb]
  by_cases closed : b = 125#u32
  · subst closed
    have inside := code_at hb (by decide)
    rw [ite_eq_left (show (125#u32).val = 125 from rfl)]
    simp only [↓reduceIte]
    step as ⟨ys, hy⟩
    step as ⟨next, hn⟩
    rw [hy]
    exact ⟨by simp [letters], by simp; scalar_tac, by scalar_tac, by scalar_tac, hn, t⟩
  · rw [ite_eq_right (show ¬ b.val = 125 from fun h => closed (UScalar.eq_of_val_eq h))]
    simp only [closed, ↓reduceIte]
    unfold copy
    step with copy_loop_spec fits run.next low _ xs pos rfl few as ⟨ys, h1, h2⟩
    step as ⟨f, hf⟩
    step with note_spec t as ⟨after, h⟩
    rw [hf] at h
    exact ⟨h1, by scalar_tac, by scalar_tac, low, rfl, h⟩

def partAt (v : Regex.View) (pos : Nat) : Option (Regex.Read (List Nat)) :=
  if pos < v.size then Regex.namePart v pos else none

theorem part_spec {v : View} (fits : v.Fits) (pos : Usize) (low : pos.val ≤ v.spec.size)
    (xs : alloc.vec.Vec U32) (few : xs.val.length ≤ pos.val)
    {log : Log} {s : Seen} (t : Tracks log s) :
    part v pos xs log ⦃ next ys after =>
      match partAt v.spec pos.val with
      | none => next = pos ∧ ys = xs ∧ after = log
      | some p => letters ys.val = letters xs.val ++ p.value ∧
        ys.val.length ≤ next.val ∧ pos.val < next.val ∧ next.val ≤ v.spec.size ∧
        Done v s p.next p.issues next after ⦄ := by
  have room := fits.size
  have size := v.spec_size
  unfold part partAt
  step as ⟨n, hn⟩
  by_cases done : pos ≥ n
  · rw [ite_eq_left done, ite_eq_right (by scalar_tac)]
    exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl⟩
  have more : pos.val < v.spec.size := by scalar_tac
  rw [ite_eq_right done, ite_eq_left more, part_generates _ _ (fits.plain pos.val)]
  step as ⟨found, hv, hp⟩
  step with scanner.identifier.is_identifier_part_spec as ⟨ok_, h⟩
  rw [hv] at h
  rw [← h]
  have wide := (fits.width_at pos.val).1
  have whole := fits.whole pos.val more
  cases ok_ with
  | true =>
    simp only [↓reduceIte]
    step as ⟨ys, hy⟩
    rw [hy, ← hv]
    exact ⟨by simp [letters], by simp; scalar_tac, by scalar_tac, by scalar_tac, hp, t⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with escaped_spec fits as ⟨o, ho⟩
    rw [← ho]
    cases o with
    | none => exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl⟩
    | some run =>
      simp only [Option.map_some] at ho ⊢
      have inside : pos.val + 2 ≤ run.next.val ∧ run.next.val ≤ v.spec.size := by
        unfold escapedAt at ho
        split at ho
        next head =>
          have two := v.inside head.2 (by decide)
          dsimp only at ho
          split at ho
          next brace =>
            have three := v.inside brace (by decide)
            split at ho
            · have eq := Option.some.inj ho
              have a := (v.spec.hexRun_bounds (pos.val + 3) 0 (v.spec.size - (pos.val + 3))).1
              have b := hexRun_inside v.spec (pos.val + 3) 0 (v.spec.size - (pos.val + 3))
              rw [← eq] at a b
              dsimp only at a b
              constructor <;> scalar_tac
            · contradiction
          next brace =>
            split at ho
            · have eq := Option.some.inj ho
              have a := (v.spec.hexRun_bounds (pos.val + 2) 0 4).1
              have b := hexRun_inside v.spec (pos.val + 2) 0 4
              rw [← eq] at a b
              dsimp only at a b
              constructor <;> scalar_tac
            · contradiction
        · contradiction
      exact written_spec fits pos run inside.1 inside.2 xs few t

theorem parts_next (v : Regex.View) {pos : Nat} {p : Regex.Read (List Nat)}
    (hit : partAt v pos = some p) (more : pos < p.next) :
    Regex.nameParts v pos = ⟨p.value ++ (Regex.nameParts v p.next).value,
      (Regex.nameParts v p.next).next, p.issues ++ (Regex.nameParts v p.next).issues⟩ := by
  unfold partAt at hit
  split at hit
  next inside =>
    rw [Regex.nameParts.eq_def, dite_eq_left inside, hit]
    dsimp only
    rw [Nat.max_eq_right (Nat.succ_le_of_lt more)]
  · contradiction

theorem parts_done (v : Regex.View) {pos : Nat} (miss : partAt v pos = none) :
    Regex.nameParts v pos = ⟨[], pos, []⟩ := by
  unfold partAt at miss
  rw [Regex.nameParts.eq_def]
  split at miss
  next inside => rw [dite_eq_left inside, miss]
  next inside => rw [dite_eq_right inside]

theorem group_name_loop_spec {v : View} (fits : v.Fits) (fuel : Nat) :
    ∀ (log : Log) (s : Seen) (xs : alloc.vec.Vec U32) (pos : Usize),
      v.spec.size - pos.val ≤ fuel → pos.val ≤ v.spec.size → xs.val.length ≤ pos.val →
      Tracks log s → group_name_loop v log xs pos ⦃ after ys next =>
        letters ys.val = letters xs.val ++ (Regex.nameParts v.spec pos.val).value ∧
        ys.val.length ≤ next.val ∧ pos.val ≤ next.val ∧ next.val ≤ v.spec.size ∧
        Done v s (Regex.nameParts v.spec pos.val).next (Regex.nameParts v.spec pos.val).issues
          next after ⦄ := by
  induction fuel with
  | zero =>
    intro log s xs pos left low few t
    have none : partAt v.spec pos.val = none := ite_eq_right (by scalar_tac)
    rw [group_name_loop.eq_def, parts_done _ none]
    step with part_spec fits pos low xs few t as ⟨next, ys, after, h⟩
    rw [none] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [↓reduceIte]
    exact (WP.spec_ok _).mpr ⟨by simp, few, Nat.le_refl _, low, rfl, t⟩
  | succ fuel ih =>
    intro log s xs pos left low few t
    rw [group_name_loop.eq_def]
    step with part_spec fits pos low xs few t as ⟨next, ys, after, h⟩
    cases hit : partAt v.spec pos.val with
    | none =>
      rw [hit] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [parts_done _ hit]
      simp only [↓reduceIte]
      exact (WP.spec_ok _).mpr ⟨by simp, few, Nat.le_refl _, low, rfl, t⟩
    | some p =>
      rw [hit] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      rw [ite_eq_right (fun e => by scalar_tac), parts_next _ hit (by rw [← h5]; exact h3), ← h5]
      apply WP.spec_mono (ih after _ ys next (by scalar_tac) h4 h2 h6)
      rintro ⟨a, b, c⟩ ⟨g1, g2, g3, g4, g5, g6⟩
      rw [h1, List.append_assoc] at g1
      rw [← Seen.note_append] at g6
      exact ⟨g1, g2, by scalar_tac, g4, g5, g6⟩

@[step]
theorem group_name_spec {v : View} (fits : v.Fits) (pos : Usize) (low : pos.val ≤ v.spec.size)
    {log : Log} {s : Seen} (t : Tracks log s) :
    group_name v pos log ⦃ r after =>
      letters r.letters.val = (Regex.groupName v.spec pos.val).value ∧
      pos.val ≤ r.next.val ∧ r.next.val ≤ v.spec.size ∧
      Done v s (Regex.groupName v.spec pos.val).next (Regex.groupName v.spec pos.val).issues
        r.next after ⦄ := by
  have room := fits.size
  have size := v.spec_size
  unfold group_name Regex.groupName
  step as ⟨first, hv, hp⟩
  step with scanner.identifier.is_identifier_start_spec as ⟨start, h⟩
  rw [hv] at h
  rw [← h]
  cases start with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with note_spec t as ⟨after, ha⟩
    exact ⟨rfl, Nat.le_refl _, low, rfl, ha⟩
  | true =>
    simp only [↓reduceIte]
    have more : pos.val < v.spec.size := by
      by_contra far
      have big : v.spec.point pos.val = Regex.beyond := by
        rw [Regex.View.point, v.spec_unit, List.getElem?_eq_none (by scalar_tac)]
        rfl
      rw [big] at h
      exact absurd h (by decide +kernel)
    have wide := (fits.width_at pos.val).1
    have whole := fits.whole pos.val more
    step as ⟨xs, hx⟩
    step with group_name_loop_spec fits _ log s xs first.next (Nat.le_refl _) (by scalar_tac)
      (by rw [hx]; simp; scalar_tac) t as ⟨after, ys, next, h1, h2, h3, h4, h5⟩
    rw [hp] at h1 h5
    refine ⟨?_, by scalar_tac, h4, h5.next, h5.log⟩
    rw [h1, hx, ← hv]
    simp [letters]

@[step]
theorem named_head_spec (v : View) (pos : Usize) :
    named_head v pos ⦃ r => r = Regex.namedHead v.spec pos.val ⦄ := by
  unfold named_head Regex.namedHead
  step as ⟨a, ha⟩
  rw [← ha]
  by_cases ha : a = 40#u32
  case neg =>
    have off : (a.val == 40) = false :=
      beq_eq_false_iff_ne.mpr fun h => ha (UScalar.eq_of_val_eq h)
    rw [ite_eq_right ha, off]
    exact (WP.spec_ok _).mpr (by simp)
  subst ha
  rw [ite_eq_left rfl, show (((40#u32 : U32).val == 40) = true) from rfl]
  step as ⟨b, hb⟩
  rw [← hb]
  by_cases hb : b = 63#u32
  case neg =>
    have off : (b.val == 63) = false :=
      beq_eq_false_iff_ne.mpr fun h => hb (UScalar.eq_of_val_eq h)
    rw [ite_eq_right hb, off]
    exact (WP.spec_ok _).mpr (by simp)
  subst hb
  rw [ite_eq_left rfl, show (((63#u32 : U32).val == 63) = true) from rfl]
  step as ⟨c, hc⟩
  rw [← hc]
  by_cases hc : c = 60#u32
  case neg =>
    have off : (c.val == 60) = false :=
      beq_eq_false_iff_ne.mpr fun h => hc (UScalar.eq_of_val_eq h)
    rw [ite_eq_right hc, off]
    exact (WP.spec_ok _).mpr (by simp)
  subst hc
  rw [ite_eq_left rfl, show (((60#u32 : U32).val == 60) = true) from rfl]
  step as ⟨d, hd⟩
  rw [← hd]
  simp only [Bool.true_and]
  split
  · rw [Std.bind_ok, WP.spec_ok]
    decide
  · rw [Std.bind_ok, WP.spec_ok]
    decide
  · next x h4 h5 =>
    have a : (d.val != 33) = true := bne_iff_ne.mpr fun h => h4 (UScalar.eq_of_val_eq h)
    have b : (d.val != 61) = true := bne_iff_ne.mpr fun h => h5 (UScalar.eq_of_val_eq h)
    rw [Std.bind_ok, WP.spec_ok, a, b]
    rfl

theorem has_named_capture_loop_spec {v : View} (fits : v.Fits) (fuel : Nat) :
    ∀ (escaped in_class : Bool) (pos : Usize), v.spec.size - pos.val ≤ fuel →
      has_named_capture_loop v escaped in_class pos ⦃ r =>
        r = Regex.scanNamed v.spec pos.val escaped in_class ⦄ := by
  have room := fits.size
  have size := v.spec_size
  induction fuel with
  | zero =>
    intro escaped in_class pos left
    rw [has_named_capture_loop.eq_def, Regex.scanNamed.eq_def]
    step as ⟨n, hn⟩
    rw [ite_eq_right (by scalar_tac), dite_eq_right (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
  | succ fuel ih =>
    intro escaped in_class pos left
    rw [has_named_capture_loop.eq_def, Regex.scanNamed.eq_def]
    step as ⟨n, hn⟩
    by_cases more : pos.val < v.spec.size
    case neg =>
      rw [ite_eq_right (by scalar_tac), dite_eq_right more]
      exact (WP.spec_ok _).mpr rfl
    rw [ite_eq_left (by scalar_tac), dite_eq_left more]
    step as ⟨c, hc⟩
    rw [← hc]
    have go : ∀ a b, (do
        let next ← pos + 1#usize
        has_named_capture_loop v a b next) ⦃ r =>
          r = Regex.scanNamed v.spec (pos.val + 1) a b ⦄ := by
      intro a b
      step as ⟨next, hp⟩
      rw [← hp]
      exact ih a b next (by scalar_tac)
    have same (k : Nat) (u : U32) (hu : u.val = k) : (c = u) = (c.val = k) := by
      rw [← hu]
      exact propext (UScalar.eq_equiv _ _)
    have c92 : decide (c = 92#u32) = (c.val == 92) := by
      rw [Bool.eq_iff_iff]
      simp [UScalar.eq_equiv]
    have c91 : (c = 91#u32) = (c.val = 91) := same 91 _ rfl
    have c47 : (c = 47#u32) = (c.val = 47) := same 47 _ rfl
    have c93 : (c != 93#u32) = (c.val != 93) := by
      rw [Bool.eq_iff_iff]
      simp [UScalar.eq_equiv]
    cases escaped with
    | true => exact go false in_class
    | false =>
      have flag : (if c = 91#u32 then ok true else if in_class = true then ok (c != 93#u32)
          else ok false : Result Bool) = ok (c.val == 91 || (in_class && c.val != 93)) := by
        rw [c93]
        simp only [c91]
        by_cases h : c.val = 91 <;> cases in_class <;> simp [h]
      cases in_class with
      | true =>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.false_and] at flag ⊢
        rw [flag, Std.bind_ok, c92]
        exact go _ _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] at flag ⊢
        simp only [c47]
        by_cases slash : c.val = 47
        · simp [slash]
        simp only [slash, ↓reduceIte, beq_iff_eq]
        step with named_head_spec as ⟨head, hh⟩
        rw [← hh]
        cases head with
        | true => exact (WP.spec_ok _).mpr rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [flag, Std.bind_ok, c92]
          exact go _ _

@[step]
theorem has_named_capture_spec {v : View} (fits : v.Fits) :
    has_named_capture v ⦃ r => r = Regex.hasNamedCapture v.spec ⦄ :=
  has_named_capture_loop_spec fits _ false false 0#usize (Nat.le_refl _)

end seedbed_typescript.check.regex.name
