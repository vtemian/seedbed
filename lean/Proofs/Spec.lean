import Aeneas
import SeedbedPython.Funs
open Aeneas Aeneas.Std Result

namespace seedbed_python

def InBounds (source : Slice U8) (tokens : List token.Token) : Prop :=
  ∀ t ∈ tokens, t.range.start.val ≤ t.range.«end».val ∧ t.range.«end».val ≤ source.length

def Ordered (tokens : List token.Token) : Prop :=
  ∀ i (h : i + 1 < tokens.length),
    tokens[i].range.«end».val ≤ tokens[i + 1].range.start.val

def EndsWithEndOfFile (source : Slice U8) (tokens : List token.Token) : Prop :=
  ∃ t, tokens.getLast? = some t ∧ t.kind = token.TokenKind.EndOfFile ∧
    t.range.start.val = source.length ∧ t.range.«end».val = source.length

def GapByte (source : Slice U8) (lo hi j : Nat) : Prop :=
  source.val[j]! = 32#u8 ∨ source.val[j]! = 9#u8 ∨ source.val[j]! = 12#u8 ∨
  ∃ k, lo ≤ k ∧ k ≤ j ∧ source.val[k]! = 92#u8 ∧
    ((source.val[k + 1]! = 10#u8 ∧ j < k + 2 ∧ k + 2 ≤ hi) ∨
     (source.val[k + 1]! = 13#u8 ∧ source.val[k + 2]! = 10#u8 ∧ j < k + 3 ∧ k + 3 ≤ hi) ∨
     (source.val[k + 1]! = 13#u8 ∧ source.val[k + 2]! ≠ 10#u8 ∧ j < k + 2 ∧ k + 2 ≤ hi))

def GapsAreSpaces (source : Slice U8) (tokens : List token.Token) : Prop :=
  (∀ t, tokens.head? = some t → ∀ j, j < t.range.start.val →
    GapByte source 0 t.range.start.val j) ∧
  ∀ i (h : i + 1 < tokens.length), ∀ j,
    tokens[i].range.«end».val ≤ j → j < tokens[i + 1].range.start.val →
      GapByte source tokens[i].range.«end».val tokens[i + 1].range.start.val j

def WellFormed (source : Slice U8) (tokens : List token.Token) : Prop :=
  InBounds source tokens ∧ Ordered tokens ∧ EndsWithEndOfFile source tokens ∧
  GapsAreSpaces source tokens

end seedbed_python
