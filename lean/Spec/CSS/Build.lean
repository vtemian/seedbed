import Spec.CSS.Body

namespace Spec.CSS

structure Mark where
  kind : Branch
  start : Nat
  first : Nat
  deriving DecidableEq, Repr

def Mark.finish (m : Mark) (stop : Nat) (block : Bool) : Row :=
  let k := if !block && m.kind == .qualifiedRule then .invalid else m.kind
  ⟨.branch k, m.start, stop, m.first⟩

structure Build where
  pending : List Mark
  rows : List Row
  deriving DecidableEq, Repr

namespace Build

def empty : Build := ⟨[], []⟩

def count (s : Build) := s.pending.length + s.rows.length

def tokens (s : Build) := s.rows.flatMap Row.tokens

def atDepth (s : Build) (offset : Nat) : Branch :=
  (s.pending[offset]?.map Mark.kind).getD .stylesheet

def beginMark (s : Build) (k : Branch) (start : Nat) : Build :=
  ⟨⟨k, start, s.rows.length⟩ :: s.pending, s.rows⟩

def leaf (s : Build) (t : Token) : Build :=
  ⟨s.pending, s.rows ++ [⟨.leaf t.kind, t.start, t.stop, s.rows.length⟩]⟩

def endMark (s : Build) (stop : Nat) (block : Bool) : Build :=
  match s.pending with
  | [] => s
  | m :: rest => ⟨rest, s.rows ++ [m.finish stop block]⟩

inductive Layers (rows : List Row) : List Mark → Nat → Prop where
  | base {i} : Forest rows 0 i → Layers rows [] i
  | push {m : Mark} {ms i} : m.kind ≠ .stylesheet → m.start = boundary rows m.first → m.first ≤ i →
      Forest rows m.first i → Layers rows ms m.first → Layers rows (m :: ms) i

structure Built (s : Build) (size p : Nat) : Prop where
  bound : p ≤ size
  body : BodyPrefix s.rows size s.rows.length
  cursor : boundary s.rows s.rows.length = p
  layers : Layers s.rows s.pending s.rows.length
  starts : ∀ m ∈ s.pending, m.start ≤ p

structure Full (s : Build) (size p : Nat) : Prop extends Built s size p where
  strict : ∀ m ∈ s.pending, m.start < p

structure Ready (s : Build) (size p : Nat) : Prop extends Built s size p where
  widths : ∀ m ms, s.pending = m :: ms →
    (m.start < p ∨ (m.kind = .value ∧ m.first = s.rows.length ∧ 0 < m.start)) ∧
    ∀ n ∈ ms, n.start < p

example : ((empty.beginMark .qualifiedRule 0).leaf ⟨.ident, 0, 3⟩).endMark 3 false =
    ⟨[], [⟨.leaf .ident, 0, 3, 0⟩, ⟨.branch .invalid, 0, 3, 0⟩]⟩ := by decide

example : ((empty.leaf ⟨.colon, 0, 1⟩).beginMark .value 1).endMark 1 false =
    ⟨[], [⟨.leaf .colon, 0, 1, 0⟩, ⟨.branch .value, 1, 1, 1⟩]⟩ := by decide

end Build
end Spec.CSS
