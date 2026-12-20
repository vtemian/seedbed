import Spec.TypeScript.Lexical.Ascii
import Spec.TypeScript.Lexical.Punctuators
import Spec.TypeScript.Lexical.Run

namespace Spec.TypeScript

abbrev PunctuatorHit := TokenKind × Nat

def punctuatorGuard (src : Source) (stop : Nat) (mode : Mode) (kind : TokenKind) : Bool :=
  if kind == .questionDot then !(src[stop]?.any Initial.digit)
  else if kind == .lessSlash then mode == .tsx && src[stop]? != some 42
  else true

def punctuatorTail (src : Source) (next : Nat) (mode : Mode) (entry : PunctuatorEntry) :
    Option PunctuatorHit := do
  let stop ← matchBytes src next entry.2
  if punctuatorGuard src stop mode entry.1 then some (entry.1, stop) else none

def punctuatorAfter (src : Source) (first : ByteStep) (mode : Mode) : Option PunctuatorHit :=
  (punctuatorTails first.value).findSome? (punctuatorTail src first.next mode)

def punctuator (src : Source) (pos : Nat) (mode : Mode) : Option PunctuatorHit := do
  let first ← readByte src pos
  punctuatorAfter src first mode

def SpellsPunctuator (src : Source) (pos : Nat) (mode : Mode) (kind : TokenKind) (stop : Nat) : Prop :=
  ∃ bs, (kind, bs) ∈ ordinaryPunctuators ∧ matchBytes src pos bs = some stop ∧
    punctuatorGuard src stop mode kind = true

def splitPunctuator (goal : Goal) (kind : TokenKind) : Option TokenKind :=
  if goal != .normal && (kind == .greaterEqual || kind == .rightShift ||
      kind == .rightShiftAssign || kind == .unsignedRightShift || kind == .unsignedRightShiftAssign)
    then some .greater
  else if goal == .typeDelimiter then
    if kind == .leftShift then some .less
    else if kind == .starAssign then some .star
    else if kind == .nullish then some .question
    else none
  else none

def contextualHit (next : Nat) (goal : Goal) (hit : PunctuatorHit) : PunctuatorHit :=
  match splitPunctuator goal hit.1 with
  | none => hit
  | some kind => (kind, next)

def contextualPunctuator (src : Source) (pos : Nat) (goal : Goal) (mode : Mode) :
    Option PunctuatorHit :=
  (punctuator src pos mode).map (contextualHit (pos + 1) goal)

def optionalChainPunctuator (src : Source) (pos : Nat) : Option Nat := do
  let (kind, stop) ← punctuator src pos .ts
  if kind == .questionDot then some stop else none

def divisionPunctuator (src : Source) (pos : Nat) : Option PunctuatorHit :=
  (punctuator src pos .ts).filter fun (k, _) => k == .slash || k == .slashAssign

def typeOpen (src : Source) (pos : Nat) (mode : Mode) : Option Nat := do
  let (kind, stop) ← contextualPunctuator src pos .typeDelimiter mode
  if kind == .less then some stop else none

def typeClose (src : Source) (pos : Nat) : Option Nat := do
  let (kind, stop) ← contextualPunctuator src pos .typeDelimiter .ts
  if kind == .greater then some stop else none

def typePrefix (src : Source) (pos : Nat) : Option PunctuatorHit :=
  (contextualPunctuator src pos .typeDelimiter .ts).filter fun (k, _) => k == .star || k == .question

end Spec.TypeScript
