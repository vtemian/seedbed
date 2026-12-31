import Spec.PHP.Full.Gap
import Spec.PHP.Full.Keywords

namespace Spec.PHP.Full.Lookahead

inductive Goal where
  | amp | fromWord | enumName
  deriving DecidableEq, Repr

def starts (s word : Source) : Bool := (s.take word.length).map Keyword.lower == word

def follows (g : Goal) (s : Source) : Bool :=
  match g with
  | .amp => s.head? == some 36 || s.take 3 == [46, 46, 46]
  | .fromWord => starts s [102, 114, 111, 109] && !s[4]?.any Label.part
  | .enumName => s.head?.any Label.start

def excluded (s : Source) : Bool :=
  starts s (Keyword.bytes "extends") || starts s (Keyword.bytes "implements")

def Match (g : Goal) (q : Gap.States) (allow : Bool) (s : Source) (pos i : Nat) : Prop :=
  ∃ gap tail, s = gap ++ tail ∧ Gap.Accepts q gap ∧ (allow ∨ gap ≠ []) ∧ follows g tail ∧
    i = pos + gap.length

def prefer (later earlier : Option Nat) : Option Nat :=
  match later with
  | some i => some i
  | none => earlier

def best (g : Goal) (q : Gap.States) (allow : Bool) (pos : Nat) : Source → Option Nat
  | [] => none
  | b :: rest =>
    prefer (best g (Gap.advance q b) true (pos + 1) rest)
      (if q.ready && allow && follows g (b :: rest) then some pos else none)

variable {g : Goal} {q : Gap.States} {allow : Bool} {pos i b : Nat} {s : Source}

theorem follows_nil (goal : Goal) : follows goal [] = false := by cases goal <;> rfl

theorem Match.bounds (h : Match g q allow s pos i) : pos ≤ i ∧ i < pos + s.length := by
  obtain ⟨gap, tail, rfl, _, _, yes, rfl⟩ := h
  cases tail with
  | nil => rw [follows_nil] at yes; contradiction
  | cons c cs =>
    rw [List.length_append, ← Nat.add_assoc]
    exact ⟨Nat.le_add_right _ _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩

theorem match_cons : Match g q allow (b :: s) pos i ↔
    ((q.ready && allow && follows g (b :: s)) ∧ i = pos) ∨
    Match g (Gap.advance q b) true s (pos + 1) i := by
  constructor
  · rintro ⟨gap, tail, eq, accepts, enabled, yes, whereAt⟩
    cases gap with
    | nil =>
      simp only [List.nil_append] at eq
      subst tail
      have ready : q.ready := Gap.run_iff.mpr accepts
      exact .inl ⟨by simp [ready, enabled.resolve_right (by simp), yes], whereAt⟩
    | cons c cs =>
      cases eq
      refine .inr ⟨cs, tail, rfl, Gap.advance_iff.mpr accepts, .inl rfl, yes, ?_⟩
      rw [whereAt, List.length_cons, Nat.add_right_comm pos 1, Nat.add_assoc]
  · rintro (⟨here, rfl⟩ | ⟨gap, tail, rfl, accepts, _, yes, rfl⟩)
    · obtain ⟨active, yes⟩ := Bool.and_eq_true_iff.mp here
      obtain ⟨ready, permitted⟩ := Bool.and_eq_true_iff.mp active
      exact ⟨[], _, rfl, .ready ready .nil, .inl permitted, yes, rfl⟩
    · exact ⟨b :: gap, tail, rfl, Gap.advance_iff.mp accepts, .inr (by simp), yes,
        by rw [List.length_cons, Nat.add_right_comm pos 1, Nat.add_assoc]⟩

theorem best_sound (h : best g q allow pos s = some i) : Match g q allow s pos i := by
  induction s generalizing q allow pos with
  | nil => contradiction
  | cons c cs ih =>
    rw [best] at h
    apply match_cons.mpr
    unfold prefer at h
    split at h
    next j eq =>
      cases h
      exact .inr (ih eq)
    next =>
      split at h
      next yes => cases h; exact .inl ⟨yes, rfl⟩
      next => contradiction

theorem Match.extend (h : Match g q allow s pos i) :
    ∃ j, best g q allow pos s = some j ∧ i ≤ j := by
  induction s generalizing q allow pos with
  | nil => exact False.elim (Nat.not_lt_of_ge h.bounds.1 h.bounds.2)
  | cons c cs ih =>
    rw [best]
    rcases match_cons.mp h with ⟨here, rfl⟩ | later
    · rw [ite_eq_left here]
      cases eq : best g (Gap.advance q c) true (i + 1) cs with
      | none => exact ⟨_, rfl, Nat.le_refl _⟩
      | some j => exact ⟨j, rfl, Nat.le_trans (Nat.le_succ _) (best_sound eq).bounds.1⟩
    · obtain ⟨j, eq, le⟩ := ih later
      rw [eq]
      exact ⟨j, rfl, le⟩

theorem best_iff : best g q allow pos s = some i ↔
    Match g q allow s pos i ∧ ∀ j, Match g q allow s pos j → j ≤ i := by
  constructor
  · intro eq
    refine ⟨best_sound eq, fun j other => ?_⟩
    obtain ⟨k, hit, le⟩ := other.extend
    rw [eq] at hit
    cases hit
    exact le
  · rintro ⟨h, longest⟩
    obtain ⟨j, eq, le⟩ := h.extend
    exact (Nat.le_antisymm (longest j (best_sound eq)) le) ▸ eq

theorem miss_iff : best g q allow pos s = none ↔ ∀ j, ¬ Match g q allow s pos j := by
  constructor
  · intro eq j h
    obtain ⟨_, hit, _⟩ := h.extend
    rw [eq] at hit
    contradiction
  · intro absent
    cases eq : best g q allow pos s with
    | none => rfl
    | some j => exact False.elim (absent j (best_sound eq))

theorem dead (h : Gap.live q = false) : best g q allow pos s = none := by
  apply miss_iff.mpr
  rintro _ ⟨_, _, _, accepts, _⟩
  exact Bool.false_ne_true (h.symm.trans (Gap.live_of_accepts accepts))

def scan (g : Goal) (q : Gap.States) (allow : Bool) (pos : Nat) (acc : Option Nat) :
    Source → Option Nat
  | [] => acc
  | b :: rest =>
    if Gap.live q then
      let found := if q.ready && allow && follows g (b :: rest) then some pos else acc
      scan g (Gap.advance q b) true (pos + 1) found rest
    else acc

theorem scan_eq (acc : Option Nat) :
    scan g q allow pos acc s = prefer (best g q allow pos s) acc := by
  induction s generalizing q allow pos acc with
  | nil => rfl
  | cons c cs ih =>
    rw [scan]
    split
    · rw [ih, best]
      cases best g (Gap.advance q c) true (pos + 1) cs <;> simp only [prefer]
      split <;> rfl
    next no => rw [dead (Bool.eq_false_iff.mpr no)]; rfl

def find (goal : Goal) (start : Nat) (rest : Source) : Option Nat :=
  scan goal Gap.initial (goal == .amp) start none rest

def Occurs (goal : Goal) (rest : Source) (start atByte : Nat) : Prop :=
  ∃ gap tail, rest = gap ++ tail ∧ Gap.Trivia gap ∧ (goal = .amp ∨ gap ≠ []) ∧
    follows goal tail ∧ atByte = start + gap.length

theorem find_eq : find g pos s = best g Gap.initial (g == .amp) pos s := by
  rw [find, scan_eq]
  cases best g Gap.initial (g == .amp) pos s <;> rfl

theorem find_iff : find g pos s = some i ↔
    Occurs g s pos i ∧ ∀ j, Occurs g s pos j → j ≤ i := by
  simp only [find_eq, best_iff, Match, Occurs, ← Gap.run_iff, Gap.trivia_iff, beq_iff_eq]

theorem absent_iff : find g pos s = none ↔ ∀ j, ¬ Occurs g s pos j := by
  simp only [find_eq, miss_iff, Match, Occurs, ← Gap.run_iff, Gap.trivia_iff, beq_iff_eq]

def read (goal : Goal) (start : Nat) (rest : Source) : Nat × Nat :=
  match goal, find goal start rest with
  | .amp, some _ => (409, start)
  | .amp, none => (410, start)
  | .fromWord, some atByte => (282, atByte + 4)
  | .fromWord, none => (281, start)
  | .enumName, some atByte =>
    (if excluded (rest.drop (atByte - start)) then 262 else 339, start)
  | .enumName, none => (262, start)

theorem starts_length {word : Source} (h : starts s word) : word.length ≤ s.length := by
  have eq := congrArg List.length (beq_iff_eq.mp h)
  simp only [List.length_map, List.length_take] at eq
  exact eq ▸ Nat.min_le_right _ _

theorem from_bounds (h : find .fromWord pos s = some i) :
    pos < i ∧ i + 4 ≤ pos + s.length := by
  obtain ⟨gap, tail, rfl, _, enabled, yes, rfl⟩ := (find_iff.mp h).1
  have ne := enabled.resolve_left (by decide)
  have len : 4 ≤ tail.length := starts_length (Bool.and_eq_true_iff.mp yes).1
  rw [List.length_append, ← Nat.add_assoc]
  exact ⟨Nat.lt_add_of_pos_right (List.length_pos_iff.mpr ne), Nat.add_le_add_left len _⟩

theorem read_bound (goal : Goal) (start : Nat) (rest : Source) :
    start ≤ (read goal start rest).2 ∧ (read goal start rest).2 ≤ start + rest.length := by
  unfold read
  split
  next => exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  next => exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  next atByte h =>
    have bounds := from_bounds h
    exact ⟨Nat.le_trans (Nat.le_of_lt bounds.1) (Nat.le_add_right _ _), bounds.2⟩
  all_goals exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩

open Keyword (bytes)

example : find .amp 6 (bytes "$x") = some 6 := by decide
example : find .amp 6 (bytes "#\nabc\n...") = some 12 := by decide
example : find .amp 6 (bytes "#\r\nabc\n$x") = none := by decide
example : find .amp 6 (bytes "//?>\n$x") = some 11 := by decide
example : find .enumName 4 (bytes "X") = none := by decide
example : find .enumName 4 (bytes "#\na\nextendsX") = some 8 := by decide
example : find .enumName 4 (bytes "#\nextendsX\nb") = some 15 := by decide
example : find .fromWord 5 (bytes "#\nfrom $x\nfrom $y") = some 15 := by decide
example : find .fromWord 5 (bytes "#\nfrom\nfrom2") = some 7 := by decide
example : find .fromWord 5 (bytes " /*x*/FrOm") = some 11 := by decide
example : find .fromWord 5 (bytes " from" ++ [255]) = none := by decide
example : find .fromWord 5 (bytes " from" ++ [0]) = some 6 := by decide
example : read .fromWord 5 (bytes "#\nfrom $x\nfrom $y") = (282, 19) := by decide
example : read .enumName 4 (bytes "#\na\nextendsX") = (262, 4) := by decide
example : read .enumName 4 (bytes "#\nImplementsX\nb") = (339, 4) := by decide
example : read .amp 6 (bytes "//?>\n$x") = (409, 6) := by decide
example : read .amp 6 (bytes "#[A]\n$x") = (410, 6) := by decide

end Spec.PHP.Full.Lookahead
