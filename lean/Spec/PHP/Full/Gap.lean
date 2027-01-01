import Spec.PHP.Tags

namespace Spec.PHP.Full.Gap

def eol (b : Nat) : Bool := b == 10 || b == 13

inductive Line : Source → Prop where
  | last {b} (endLine : eol b) : Line [b]
  | more {b s} (valid : b ≠ 0 ∧ eol b = false) (rest : Line s) : Line (b :: s)

inductive Block : Bool → Source → Prop where
  | last : Block true [47]
  | star {prev s} (rest : Block true s) : Block prev (42 :: s)
  | more {prev b s} (valid : b ≠ 0 ∧ b ≠ 42 ∧ (prev = false ∨ b ≠ 47))
      (rest : Block false s) : Block prev (b :: s)

inductive Piece : Source → Prop where
  | white {b} (ws : space b) : Piece [b]
  | shortHash {b} (endLine : eol b) : Piece [35, b]
  | hash {b s} (first : b ≠ 0 ∧ b ≠ 91) (rest : Line s) : Piece (35 :: b :: s)
  | line {s} (body : Line s) : Piece (47 :: 47 :: s)
  | block {s} (body : Block false s) : Piece (47 :: 42 :: s)

inductive Trivia : Source → Prop where
  | nil : Trivia []
  | cons {t s} (one : Piece t) (rest : Trivia s) : Trivia (t ++ s)

theorem Piece.progress {s : Source} (h : Piece s) : 0 < s.length := by
  cases h <;> simp

structure States where
  ready : Bool
  hash : Bool
  slash : Bool
  line : Bool
  block : Bool
  star : Bool
  deriving DecidableEq, Repr

def initial : States := ⟨true, false, false, false, false, false⟩

def advance (q : States) (b : Nat) : States :=
  { ready := (q.ready && space b) || ((q.hash || q.line) && eol b) || (q.star && b == 47)
    hash := q.ready && b == 35
    slash := q.ready && b == 47
    line := (q.hash && b != 0 && b != 91) || (q.slash && b == 47) || (q.line && b != 0 && !eol b)
    block := (q.slash && b == 42) || ((q.block || (q.star && b != 47)) && b != 0 && b != 42)
    star := (q.block || q.star) && b == 42 }

def run (q : States) (s : Source) : States := s.foldl advance q

theorem run_append (q : States) (s t : Source) : run q (s ++ t) = run (run q s) t :=
  List.foldl_append

def live (q : States) : Bool :=
  q.ready || q.hash || q.slash || q.line || q.block || q.star

inductive Accepts (q : States) : Source → Prop where
  | ready {s} (on : q.ready) (rest : Trivia s) : Accepts q s
  | shortHash {b s} (on : q.hash) (endLine : eol b) (rest : Trivia s) : Accepts q (b :: s)
  | hash {b t s} (on : q.hash) (first : b ≠ 0 ∧ b ≠ 91) (body : Line t)
      (rest : Trivia s) : Accepts q (b :: (t ++ s))
  | slashLine {t s} (on : q.slash) (body : Line t) (rest : Trivia s) : Accepts q (47 :: (t ++ s))
  | slashBlock {t s} (on : q.slash) (body : Block false t) (rest : Trivia s) : Accepts q (42 :: (t ++ s))
  | line {t s} (on : q.line) (body : Line t) (rest : Trivia s) : Accepts q (t ++ s)
  | block {t s} (on : q.block) (body : Block false t) (rest : Trivia s) : Accepts q (t ++ s)
  | star {t s} (on : q.star) (body : Block true t) (rest : Trivia s) : Accepts q (t ++ s)

variable {q : States} {s : Source} {b : Nat}

private theorem consume (h : Accepts q s) : ∀ a t, s = a :: t → Accepts (advance q a) t := by
  cases h with
  | ready on pieces =>
    cases pieces with
    | nil => simp
    | cons one rest =>
      cases one with
      | white ws =>
        intro a t eq
        cases eq
        exact .ready (by simp [advance, on, ws]) rest
      | shortHash endLine =>
        intro a t eq
        cases eq
        exact .shortHash (by simp [advance, on]) endLine rest
      | hash first body =>
        intro a t eq
        cases eq
        exact .hash (by simp [advance, on]) first body rest
      | line body =>
        intro a t eq
        cases eq
        exact .slashLine (by simp [advance, on]) body rest
      | block body =>
        intro a t eq
        cases eq
        exact .slashBlock (by simp [advance, on]) body rest
  | shortHash on endLine rest =>
    intro a t eq
    cases eq
    exact .ready (by simp [advance, on, endLine]) rest
  | hash on first body rest =>
    intro a t eq
    cases eq
    exact .line (by simp [advance, on, first.1, first.2]) body rest
  | slashLine on body rest =>
    intro a t eq
    cases eq
    exact .line (by simp [advance, on]) body rest
  | slashBlock on body rest =>
    intro a t eq
    cases eq
    exact .block (by simp [advance, on]) body rest
  | line on body rest =>
    cases body with
    | last endLine =>
      intro a t eq
      cases eq
      exact .ready (by simp [advance, on, endLine]) rest
    | more valid tail =>
      intro a t eq
      cases eq
      exact .line (by simp [advance, on, valid.1, valid.2]) tail rest
  | block on body rest =>
    cases body with
    | star tail =>
      intro a t eq
      cases eq
      exact .star (by simp [advance, on]) tail rest
    | more valid tail =>
      intro a t eq
      cases eq
      exact .block (by simp [advance, on, valid.1, valid.2.1]) tail rest
  | star on body rest =>
    cases body with
    | last =>
      intro a t eq
      cases eq
      exact .ready (by simp [advance, on]) rest
    | star tail =>
      intro a t eq
      cases eq
      exact .star (by simp [advance, on]) tail rest
    | more valid tail =>
      intro a t eq
      cases eq
      have ne := valid.2.2.resolve_left (by decide)
      exact .block (by simp [advance, on, valid.1, valid.2.1, ne]) tail rest

private theorem restore (h : Accepts (advance q b) s) : Accepts q (b :: s) := by
  cases h with
  | ready on rest =>
    simp [advance] at on
    rcases on with ((⟨a, ws⟩ | ⟨a | a, endLine⟩) | ⟨a, rfl⟩)
    · exact .ready a (.cons (.white ws) rest)
    · exact .shortHash a endLine rest
    · exact .line a (.last endLine) rest
    · exact .star a .last rest
  | shortHash on endLine rest =>
    simp [advance] at on
    obtain ⟨a, rfl⟩ := on
    exact .ready a (.cons (.shortHash endLine) rest)
  | hash on first body rest =>
    simp [advance] at on
    obtain ⟨a, rfl⟩ := on
    exact .ready a (.cons (.hash first body) rest)
  | slashLine on body rest =>
    simp [advance] at on
    obtain ⟨a, rfl⟩ := on
    exact .ready a (.cons (.line body) rest)
  | slashBlock on body rest =>
    simp [advance] at on
    obtain ⟨a, rfl⟩ := on
    exact .ready a (.cons (.block body) rest)
  | line on body rest =>
    simp [advance] at on
    rcases on with ((⟨⟨a, nz⟩, ne⟩ | ⟨a, rfl⟩) | ⟨⟨a, nz⟩, cont⟩)
    · exact .hash a ⟨nz, ne⟩ body rest
    · exact .slashLine a body rest
    · exact .line a (.more ⟨nz, cont⟩ body) rest
  | block on body rest =>
    simp [advance] at on
    rcases on with (⟨a, rfl⟩ | ⟨⟨a | ⟨a, ne⟩, nz⟩, plain⟩)
    · exact .slashBlock a body rest
    · exact .block a (.more ⟨nz, plain, .inl rfl⟩ body) rest
    · exact .star a (.more ⟨nz, plain, .inr ne⟩ body) rest
  | star on body rest =>
    simp [advance] at on
    rcases on with ⟨a | a, rfl⟩
    · exact .block a (.star body) rest
    · exact .star a (.star body) rest

theorem advance_iff : Accepts (advance q b) s ↔ Accepts q (b :: s) :=
  ⟨restore, fun h => consume h b s rfl⟩

theorem run_iff : (run q s).ready ↔ Accepts q s := by
  induction s generalizing q with
  | nil =>
    refine ⟨fun on => .ready on .nil, ?_⟩
    suffices ∀ t, Accepts q t → t = [] → q.ready from fun h => this _ h rfl
    intro t h
    cases h with
    | ready on _ => exact fun _ => on
    | line _ body _ => cases body <;> simp
    | block _ body _ => cases body <;> simp
    | star _ body _ => cases body <;> simp
    | _ => simp
  | cons a t ih => exact (ih (q := advance q a)).trans advance_iff

theorem trivia_iff : (run initial s).ready ↔ Trivia s := by
  rw [run_iff]
  refine ⟨?_, fun rest => .ready rfl rest⟩
  intro h
  cases h with
  | ready _ rest => exact rest
  | _ => simp [initial] at *

theorem live_of_accepts (h : Accepts q s) : live q := by
  cases h <;> simp_all [live]

theorem dead (h : live q = false) : (run q s).ready = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact Bool.false_ne_true (h.symm.trans (live_of_accepts (run_iff.mp yes)))

example : (run initial []).ready := by decide
example : (run initial [35, 10]).ready && (run initial [35, 10]).line := by decide
example : (run initial [35, 10, 97, 98, 99, 10]).ready := by decide
example : (run initial [35, 13, 10, 97, 10]).ready = false := by decide
example : (run initial [35, 91, 13]).ready = false := by decide
example : (run initial [32, 47, 47, 63, 62, 10, 9, 47, 42, 42, 42, 47]).ready := by decide
example : (run initial [47, 47, 0, 10]).ready = false := by decide
example : (run initial [47, 42, 0, 42, 47]).ready = false := by decide
example : (run initial [47, 42, 47]).ready = false := by decide
example : (run initial [47, 42, 42, 47, 42, 47]).ready = false := by decide

end Spec.PHP.Full.Gap
