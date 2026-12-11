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

def GapsAreSpaces (source : Slice U8) (tokens : List token.Token) : Prop :=
  (∀ t, tokens.head? = some t → ∀ j, j < t.range.start.val → source.val[j]! = 32#u8) ∧
  ∀ i (h : i + 1 < tokens.length), ∀ j,
    tokens[i].range.«end».val ≤ j → j < tokens[i + 1].range.start.val → source.val[j]! = 32#u8

def WellFormed (source : Slice U8) (tokens : List token.Token) : Prop :=
  InBounds source tokens ∧ Ordered tokens ∧ EndsWithEndOfFile source tokens ∧
  GapsAreSpaces source tokens

end seedbed_python
