import Spec.PHP.Full.Keywords
import Spec.PHP.Whitespace

namespace Spec.PHP.Full.Cast

open Keyword (bytes lower)

inductive Status where
  | ordinary
  | deprecated
  | removed
  | unsupported
  deriving DecidableEq, Repr

abbrev Form := Nat × Status
abbrev Hit := Form × Nat

def entries : List (Source × Form) :=
  [(bytes "int", 381, .ordinary), (bytes "integer", 381, .deprecated),
   (bytes "float", 382, .ordinary), (bytes "double", 382, .deprecated),
   (bytes "real", 382, .removed), (bytes "string", 383, .ordinary),
   (bytes "binary", 383, .deprecated), (bytes "array", 384, .ordinary),
   (bytes "object", 385, .ordinary), (bytes "bool", 386, .ordinary),
   (bytes "boolean", 386, .deprecated), (bytes "unset", 387, .unsupported),
   (bytes "void", 388, .ordinary)]

abbrev gap := blank

def lookup (word : Source) : Option Form := entries.lookup (word.map lower)

def finish (s : Source) (pos : Nat) (form : Form) : Option Hit :=
  let n := (s.takeWhile gap).length
  if (s.drop n).head? = some 41 then some (form, pos + n + 1) else none

def name (s : Source) (pos : Nat) : Option Hit :=
  let word := s.takeWhile Label.part
  (lookup word).bind fun form => finish (s.drop word.length) (pos + word.length) form

def inside (s : Source) (pos : Nat) : Option Hit :=
  let n := (s.takeWhile gap).length
  name (s.drop n) (pos + n)

def read (s : Source) (pos : Nat) : Option Hit :=
  match s with
  | 40 :: rest => inside rest (pos + 1)
  | _ => none

def Match (s : Source) (pos : Nat) (hit : Hit) : Prop :=
  ∃ left word right rest : Source,
    s = 40 :: (left ++ (word ++ (right ++ 41 :: rest))) ∧
    left.all gap ∧ (word.map lower, hit.1) ∈ entries ∧ right.all gap ∧
    hit.2 = pos + 1 + left.length + word.length + right.length + 1

variable {s word : Source} {pos : Nat} {form : Form} {hit : Hit}

theorem inventory : entries.length = 13 ∧ (entries.map Prod.fst).Nodup ∧
    ((entries.filter fun e => decide (e.2.2 = .ordinary)).map (fun e => e.2.1)) =
      [381, 382, 383, 384, 385, 386, 388] := by decide +kernel

theorem lookup_iff : lookup word = some form ↔ (word.map lower, form) ∈ entries := by
  constructor
  · intro h
    obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp h
    rw [eq]
    exact List.mem_append_right _ List.mem_cons_self
  · intro h
    have hits : entries.all (fun e => decide (entries.lookup e.1 = some e.2)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hits _ h)

theorem letters (h : (word.map lower, form) ∈ entries) :
    3 ≤ word.length ∧ word.length ≤ 7 ∧ ∀ b ∈ word, Label.part b ∧ gap b = false := by
  have inv : entries.all (fun e => decide (3 ≤ e.1.length ∧ e.1.length ≤ 7) &&
      e.1.all (fun b => decide (97 ≤ b ∧ b ≤ 122))) = true := by decide +kernel
  obtain ⟨len, chars⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp inv _ h)
  simp only [decide_eq_true_eq, List.length_map] at len
  refine ⟨len.1, len.2, ?_⟩
  intro b mem
  have range : 97 ≤ lower b ∧ lower b ≤ 122 :=
    of_decide_eq_true (List.all_eq_true.mp chars _ (List.mem_map_of_mem (f := lower) mem))
  unfold lower at range
  simp [Label.part, Label.start, gap, blank]
  split at range <;> grind

private theorem prefix_split {xs ys : Source} (h : xs <+: ys) :
    ys = xs ++ ys.drop xs.length := by
  obtain ⟨tail, rfl⟩ := h
  simp

private theorem take_exact {f : Nat → Bool} {xs ys : Source}
    (all : xs.all f) (last : ∀ b ∈ ys.head?, f b = false) : (xs ++ ys).takeWhile f = xs := by
  rw [List.takeWhile_append_of_pos (List.all_eq_true.mp all)]
  cases ys with
  | nil => simp
  | cons c cs => simp [last c (by simp)]

theorem sound (h : read s pos = some hit) : Match s pos hit := by
  unfold read at h
  split at h
  next rest =>
    let left := rest.takeWhile gap
    let body := rest.drop left.length
    let text := body.takeWhile Label.part
    let tail := body.drop text.length
    let right := tail.takeWhile gap
    change (lookup text).bind (finish tail (pos + 1 + left.length + text.length)) = some hit at h
    obtain ⟨id, found, result⟩ := Option.bind_eq_some_iff.mp h
    change finish tail (pos + 1 + left.length + text.length) id = some hit at result
    dsimp only [finish] at result
    split at result
    next hclose =>
      cases result
      have close : (tail.drop right.length).head? = some 41 := hclose
      obtain ⟨suffix, eq⟩ := List.head?_eq_some_iff.mp close
      refine ⟨left, text, right, suffix, ?_, List.all_takeWhile, lookup_iff.mp found, List.all_takeWhile, rfl⟩
      have h1 : rest = left ++ body := prefix_split (List.takeWhile_prefix gap)
      have h2 : body = text ++ tail := prefix_split (List.takeWhile_prefix Label.part)
      have h3 : tail = right ++ 41 :: suffix := by rw [← eq]; exact prefix_split (List.takeWhile_prefix gap)
      exact congrArg (List.cons 40) (h1.trans (congrArg (left ++ ·) (h2.trans (congrArg (text ++ ·) h3))))
    next => contradiction
  next => contradiction

private theorem gap_end {right rest : Source} (all : right.all gap) :
    ∀ b ∈ (right ++ 41 :: rest).head?, Label.part b = false := by
  cases right with
  | nil => simp [Label.part, Label.start]
  | cons c cs =>
    have h := List.all_eq_true.mp all c List.mem_cons_self
    simp [gap, blank] at h
    rcases h with rfl | rfl <;> simp [Label.part, Label.start]

theorem complete (h : Match s pos hit) : read s pos = some hit := by
  obtain ⟨left, text, right, rest, rfl, l, mem, r, stop⟩ := h
  obtain ⟨lo, _, all⟩ := letters mem
  have before : ∀ b ∈ (text ++ (right ++ 41 :: rest)).head?, gap b = false := by
    cases text with
    | nil => simp at lo
    | cons c cs => simp [(all c List.mem_cons_self).2]
  have chars := List.all_eq_true.mpr (fun b hb => (all b hb).1)
  have last : ∀ b ∈ (41 :: rest).head?, gap b = false := by simp [gap, blank]
  simp only [read, inside, take_exact l before, List.drop_left, name,
    take_exact chars (gap_end (rest := rest) r), lookup_iff.mpr mem, Option.bind_some, finish,
    take_exact r last, List.head?_cons, ite_true]
  exact congrArg some (Prod.ext rfl stop.symm)

theorem read_iff : read s pos = some hit ↔ Match s pos hit := ⟨sound, complete⟩

theorem miss_iff : read s pos = none ↔ ∀ out, ¬ Match s pos out := by
  simp only [← read_iff]
  cases read s pos <;> simp

theorem bounds (h : read s pos = some hit) :
    pos + 5 ≤ hit.2 ∧ hit.2 ≤ pos + s.length := by
  obtain ⟨left, text, right, rest, rfl, _, mem, _, stop⟩ := sound h
  have lo := (letters mem).1
  simp only [List.length_cons, List.length_append]
  grind

example : read (bytes "( Int )1") 2 = some ((381, .ordinary), 9) := by decide +kernel
example : read (bytes "(BoOlEaN)") 0 = some ((386, .deprecated), 9) := by decide +kernel
example : read (bytes "(\treal)") 0 = some ((382, .removed), 7) := by decide +kernel
example : read (bytes "(unset)") 1 = some ((387, .unsupported), 8) := by decide +kernel
example : read (bytes "(void)") 0 = some ((388, .ordinary), 6) := by decide +kernel
example : read (bytes "(int\n)") 0 = none := by decide +kernel
example : read (bytes "(integer2)") 0 = none := by decide +kernel
example : read (bytes "(int") 0 = none := by decide +kernel
example : read [40, 105, 110, 116, 0, 41] 0 = none := by decide +kernel

end Spec.PHP.Full.Cast
