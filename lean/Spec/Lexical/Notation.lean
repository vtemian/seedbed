import Spec.Lexical.Basic

namespace Spec.Lexical

inductive Re where
  | nothing
  | empty
  | char (p : Nat → Bool)
  | seq (a b : Re)
  | alt (a b : Re)
  | star (a : Re)

namespace Re

def opt (a : Re) : Re := .alt .empty a

def plus (a : Re) : Re := .seq a (.star a)

def seqs : List Re → Re
  | [] => .empty
  | [a] => a
  | a :: rest => .seq a (seqs rest)

def alts : List Re → Re
  | [] => .nothing
  | [a] => a
  | a :: rest => .alt a (alts rest)

def range (lo hi : Char) : Re := .char (between lo hi)

def lit (text : String) : Re := seqs (text.toList.map fun ch => .char (is ch))

def nullable : Re → Bool
  | nothing => false
  | empty => true
  | char _ => false
  | seq a b => a.nullable && b.nullable
  | alt a b => a.nullable || b.nullable
  | star _ => true

def deriv (c : Nat) : Re → Re
  | nothing => nothing
  | empty => nothing
  | char p => if p c then empty else nothing
  | seq a b => if a.nullable then alt (seq (a.deriv c) b) (b.deriv c) else seq (a.deriv c) b
  | alt a b => alt (a.deriv c) (b.deriv c)
  | star a => seq (a.deriv c) (star a)

def accepts (r : Re) (w : List Nat) : Bool := (w.foldl (fun r c => r.deriv c) r).nullable

def longest (r : Re) : List Nat → Option Nat
  | [] => if r.nullable then some 0 else none
  | c :: w =>
    match (r.deriv c).longest w with
    | some n => some (n + 1)
    | none => if r.nullable then some 0 else none

def live : Re → Bool
  | nothing => false
  | empty => true
  | char _ => true
  | seq a b => a.live && b.live
  | alt a b => a.live || b.live
  | star _ => true

def scanned (r : Re) : List Nat → Nat
  | [] => 0
  | c :: w => if (r.deriv c).live then (r.deriv c).scanned w + 1 else 0

end Re

end Spec.Lexical
