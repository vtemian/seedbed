import Spec.TypeScript.Combinators
import Spec.TypeScript.Lexical.Trace

namespace Spec.TypeScript.Initial.Doc

structure Reader where
  mode : Mode
  entry : Option Nat := none
  deriving DecidableEq, Repr

def Reader.enter (d : Reader) (r : Rule) (pos : Nat) : Reader :=
  { d with entry := jsdocEntry d.entry r pos }

@[simp] theorem Reader.reenter (d : Reader) (pos : Nat) (r : Rule) (p : Nat) :
    (d.enter .jsdoc_parameter_type pos).enter r p = d.enter .jsdoc_parameter_type pos := by
  cases h : d.entry <;> simp [Reader.enter, h, jsdocEntry]

def takeStar : ScanResult → Option Token
  | .error _ => none
  | .ok t => if t.kind = .star ∧ t.precedingLineBreak then some t else none

def Reader.star (d : Reader) (src : Source) (pos : Nat) : Option Token :=
  match d.entry with
  | none => none
  | some entry => if entry < pos then takeStar (Initial.scan src pos .normal d.mode) else none

def shifted (pos : Nat) (star : Option Token) : Nat :=
  match star with
  | none => pos
  | some t => t.span.stop

def Reader.probe (d : Reader) (src : Source) (pos : Nat) : Nat :=
  shifted pos (d.star src pos)

structure Packet where
  star : Option Token
  raw : Token
  deriving DecidableEq, Repr

def Packet.logical (x : Packet) : Token := withAsterisk (x.star, x.raw)
def Packet.tokens (x : Packet) : List Token := x.star.toList ++ [x.raw]

def finish (star : Option Token) : ScanResult → Except Diagnostic Packet
  | .error e => .error e
  | .ok t => .ok ⟨star, t⟩

def Reader.read (d : Reader) (src : Source) (pos : Nat) (goal : Goal) : Except Diagnostic Packet :=
  let pre := if goal = .jsxChild then none else d.star src pos
  finish pre (Initial.scan src (shifted pos pre) goal d.mode)

def Reader.scan (d : Reader) (src : Source) (pos : Nat) (goal : Goal) : ScanResult :=
  match d.read src pos goal with
  | .error e => .error e
  | .ok p => .ok p.logical

@[simp] theorem scan_plain (src : Source) (pos : Nat) (goal : Goal) (mode : Mode) :
    Reader.scan ⟨mode, none⟩ src pos goal = Initial.scan src pos goal mode := by
  simp only [Reader.scan, Reader.read, Reader.star, ite_self, shifted]
  cases Initial.scan src pos goal mode <;> rfl

@[simp] theorem scan_child (d : Reader) (src : Source) (pos : Nat) :
    d.scan src pos .jsxChild = Initial.scan src pos .jsxChild d.mode := by
  simp only [Reader.scan, Reader.read, ↓reduceIte, shifted]
  cases Initial.scan src pos .jsxChild d.mode <;> rfl

theorem Reader.star_hit {d : Reader} {src : Source} {pos : Nat} {t : Token}
    (h : d.star src pos = some t) : Initial.scan src pos .normal d.mode = .ok t ∧
    t.kind = .star ∧ t.precedingLineBreak = true := by
  unfold Reader.star at h
  split at h
  · contradiction
  split at h
  · unfold takeStar at h
    split at h
    · contradiction
    next scan =>
      split at h
      next cond => cases h; exact ⟨scan, cond⟩
      · contradiction
  · contradiction

theorem Reader.read_hit {d : Reader} {src : Source} {pos : Nat} {goal : Goal} {x : Packet}
    (h : d.read src pos goal = .ok x) :
    x.star = (if goal = .jsxChild then none else d.star src pos) ∧
    Initial.scan src (shifted pos x.star) goal d.mode = .ok x.raw := by
  let pre := if goal = .jsxChild then none else d.star src pos
  change finish pre (Initial.scan src (shifted pos pre) goal d.mode) = .ok x at h
  cases hs : Initial.scan src (shifted pos pre) goal d.mode with
  | error => rw [hs] at h; cases h
  | ok t =>
    rw [hs] at h
    cases h
    exact ⟨rfl, hs⟩

theorem Packet.observable (x : Packet) : x.logical.kind = x.raw.kind ∧
    x.logical.span = x.raw.span ∧ x.logical.goal = x.raw.goal ∧ x.logical.flags = x.raw.flags := by
  rcases x with ⟨_ | _, _⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem Reader.bounds {d : Reader} {src : Source} {pos : Nat} {goal : Goal} {x : Packet}
    (h : d.read src pos goal = .ok x) :
    pos ≤ x.raw.span.stop ∧ x.raw.span.stop ≤ src.length ∧
      (x.raw.kind ≠ .eof → pos < x.raw.span.stop) := by
  obtain ⟨pre, hs⟩ := Reader.read_hit h
  have shift : pos ≤ shifted pos x.star := by
    rw [pre]
    split
    · exact Nat.le_refl _
    cases he : d.star src pos with
    | none => exact Nat.le_refl _
    | some t => exact (scan_valid (Reader.star_hit he).1).1.1.bounds.1
  obtain ⟨hv, _, advance⟩ := scan_valid hs
  exact ⟨Nat.le_trans shift hv.1.bounds.1, hv.1.bounds.2, fun hn => Nat.lt_of_le_of_lt shift (advance hn)⟩

end Spec.TypeScript.Initial.Doc
