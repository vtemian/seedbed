import Spec.CSS.Stream

namespace Spec.CSS

def closeFor : Kind → Option Kind
  | .function | .openParen => some .closeParen
  | .openBracket => some .closeBracket
  | .openBrace => some .closeBrace
  | _ => none

structure Pairing where
  pending : List (Nat × Kind)
  ends : List Nat
  deriving DecidableEq, Repr

namespace Pairing

def empty : Pairing := ⟨[], []⟩

def advance (size : Nat) (p : Pairing) (t : Token) : Pairing :=
  let i := p.ends.length
  match closeFor t.kind with
  | some close => ⟨(i, close) :: p.pending, p.ends ++ [size]⟩
  | none =>
    match p.pending with
    | (j, close) :: rest =>
      if t.kind = close then ⟨rest, p.ends.set j (i + 1) ++ [i + 1]⟩
      else ⟨p.pending, p.ends ++ [i + 1]⟩
    | [] => ⟨[], p.ends ++ [i + 1]⟩

def run (size : Nat) (p : Pairing) (ts : List Token) : Pairing :=
  ts.foldl (advance size) p

end Pairing

def componentEnds (ts : List Token) : List Nat :=
  (Pairing.empty.run ts.length ts).ends

private def kinds (ks : List Kind) : List Token :=
  ks.map (fun k => ⟨k, 0, 0⟩)

example : componentEnds (kinds [.function, .openBracket, .closeParen, .closeBracket,
    .closeParen, .eof]) = [5, 4, 3, 4, 5, 6] := by decide

example : componentEnds (kinds [.openBrace, .openParen, .closeBrace, .eof]) =
    [4, 4, 3, 4] := by decide

example : componentEnds (kinds [.openBrace, .openParen, .closeParen, .closeBrace,
    .semicolon, .eof]) = [4, 3, 3, 4, 5, 6] := by decide

end Spec.CSS
