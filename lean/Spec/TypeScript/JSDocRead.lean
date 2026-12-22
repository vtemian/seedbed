import Spec.TypeScript.Form

namespace Spec.TypeScript.Initial

variable {Out : Rule → Type} {r : Rule} {α : Type}

def leadingAsterisk : Form Out r Token :=
  .guard (fun _ t => t.precedingLineBreak) (tok .star)

def jsdocPrefix (entry : Nat) : Form Out r (Option Token) :=
  opt (.attempt (.map Prod.snd
    (.seq (.guard (fun _ p => entry < p) .here) leadingAsterisk)))

def withAsterisk : Option Token × Token → Token
  | (none, t) => t
  | (some star, t) => { t with leading := star.leading ++ t.leading }

def jsdocToken (entry : Nat) (goal : Goal) (a : Form Out r Token) : Form Out r Token :=
  if goal = .jsxChild then a else .map withAsterisk (.seq (jsdocPrefix entry) a)

def jsdocProbe (entry : Nat) (a : Form Out r α) : Form Out r α :=
  .observe (.map Prod.snd (.seq (jsdocPrefix entry) a))

def Form.jsdoc (entry : Nat) : {α : Type} → Form Out r α → Form Out r α
  | _, .here => .here
  | _, .context => .context
  | _, .source => .source
  | _, .peek g => .observe (jsdocToken entry g (.peek g))
  | _, .numberAhead => jsdocProbe entry .numberAhead
  | _, .stringAhead => jsdocProbe entry .stringAhead
  | _, .malformedToken => jsdocProbe entry .malformedToken
  | _, .tok g k => jsdocToken entry g (.tok g k)
  | _, .name g role => jsdocToken entry g (.name g role)
  | _, .ref s => .ref s
  | _, .within scope a => .within scope (a.jsdoc entry)
  | _, .seq a b => .seq (a.jsdoc entry) (b.jsdoc entry)
  | _, .scopedSeq scope a b => .scopedSeq scope (a.jsdoc entry) (b.jsdoc entry)
  | _, .suffix allow a b => .suffix allow (a.jsdoc entry) (b.jsdoc entry)
  | _, .map f a => .map f (a.jsdoc entry)
  | _, .tag label a => .tag label (a.jsdoc entry)
  | _, .guard f a => .guard f (a.jsdoc entry)
  | _, .validate f a => .validate f (a.jsdoc entry)
  | _, .choice a b => .choice (a.jsdoc entry) (b.jsdoc entry)
  | _, .look a => .look (a.jsdoc entry)
  | _, .observe a => .observe (a.jsdoc entry)
  | _, .attempt a => .attempt (a.jsdoc entry)
  | _, .cut a => .cut (a.jsdoc entry)
  | _, .many a => .many (a.jsdoc entry)
  | _, .through f a => .through f (a.jsdoc entry)

def Form.inJSDoc (entry : Option Nat) (a : Form Out r α) : Form Out r α :=
  match entry with
  | none => a
  | some p => a.jsdoc p

theorem withAsterisk_lineBreak (star t : Token) :
    (withAsterisk (some star, t)).precedingLineBreak =
      (star.precedingLineBreak || t.precedingLineBreak) := by
  simp [withAsterisk, Token.precedingLineBreak]

end Spec.TypeScript.Initial
