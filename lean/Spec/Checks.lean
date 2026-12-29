import Spec.Actions
import Spec.FutureName
import Spec.UnicodeName

namespace Spec

inductive CheckError where
  | mixedBytes
  | conversion
  | escape
  | intTooLong
  | invalidField
  | futureFeature
  | complexPart
  deriving DecidableEq

namespace Check

def byteAt (src : List Nat) (p : Nat) : Nat := src.getD p 0

def bytesIn (src : List Nat) (start stop : Nat) : List Nat :=
  ((src ++ List.replicate stop 0).drop start).take (stop - start)

def isQuote (b : Nat) : Bool := b == 39 || b == 34

def isDigit (b : Nat) : Bool := 48 ≤ b && b ≤ 57

def isHex (b : Nat) : Bool := isDigit b || (97 ≤ b && b ≤ 102) || (65 ≤ b && b ≤ 70)

def isAscii (b : Nat) : Bool := b < 128

structure Prefix where
  quoteAt : Nat
  raw : Bool
  bytes : Bool

def stringPrefix (src : List Nat) (start stop : Nat) : Prefix :=
  let pre := (bytesIn src start stop).takeWhile (fun b => !isQuote b)
  ⟨start + pre.length, pre.any (fun b => b == 114 || b == 82), pre.any (fun b => b == 98 || b == 66)⟩

def isStringStart (k : TokenKind) : Bool :=
  k == .String || k == .FstringStart || k == .TstringStart

def isStringEnd (k : TokenKind) : Bool :=
  k == .String || k == .FstringEnd || k == .TstringEnd

def isBytesLiteral (src : List Nat) (t : Tok) : Bool :=
  t.kind == .String && (stringPrefix src t.start t.stop).bytes

def mixedAt (src : List Nat) (toks : List Tok) (i : Nat) : Bool :=
  match toks[i]?, toks[i + 1]? with
  | some x, some y =>
    isStringEnd x.kind && isStringStart y.kind && isBytesLiteral src x != isBytesLiteral src y
  | _, _ => false

def conversionNameOk (src : List Nat) (t : Tok) : Bool :=
  let (letter, width) := conversionLetter src t.start
  decide (t.stop > t.start) && t.stop - t.start == width &&
    (letter == 115 || letter == 114 || letter == 97)

def conversionAt (src : List Nat) (toks : List Tok) (i : Nat) : Bool :=
  match toks[i]?, toks[i + 1]? with
  | some x, some y =>
    x.kind == .Exclamation && !(y.kind == .Name && y.start == x.stop && conversionNameOk src y)
  | some x, none => x.kind == .Exclamation
  | none, _ => false

inductive Esc where
  | next (n : Nat)
  | invalid

def hexRun (src : List Nat) (from_ stop count : Nat) : Bool :=
  (List.range count).all (fun o => decide (from_ + o < stop) && isHex (byteAt src (from_ + o)))

def unicodeRangeOk (src : List Nat) (from_ : Nat) : Bool :=
  byteAt src from_ == 48 && byteAt src (from_ + 1) == 48 &&
    (byteAt src (from_ + 2) == 48 || (byteAt src (from_ + 2) == 49 && byteAt src (from_ + 3) == 48))

def seekClose (src : List Nat) (stop : Nat) : Nat → Nat → Nat
  | 0, pos => pos
  | fuel + 1, pos => if pos < stop && byteAt src pos != 125 then seekClose src stop fuel (pos + 1) else pos

def namedEscape (src : List Nat) (from_ stop : Nat) : Esc :=
  if from_ ≥ stop || byteAt src from_ != 123 then .invalid
  else
    let pos := seekClose src stop stop (from_ + 1)
    if pos < stop && pos > from_ + 1 && unicodeName src (from_ + 1) pos then .next (pos + 1)
    else .invalid

def fixedEscape (ok : Bool) (next : Nat) : Esc := if ok then .next next else .invalid

def escapeStep (src : List Nat) (at_ stop : Nat) (bytes : Bool) : Esc :=
  if at_ + 1 ≥ stop then .next stop
  else
    let letter := byteAt src (at_ + 1)
    if letter == 120 then fixedEscape (hexRun src (at_ + 2) stop 2) (at_ + 4)
    else if bytes then .next (at_ + 2)
    else if letter == 117 then fixedEscape (hexRun src (at_ + 2) stop 4) (at_ + 6)
    else if letter == 85 then
      fixedEscape (hexRun src (at_ + 2) stop 8 && unicodeRangeOk src (at_ + 2)) (at_ + 10)
    else if letter == 78 then namedEscape src (at_ + 2) stop
    else .next (at_ + 2)

def scanEscapes (src : List Nat) (stop : Nat) (bytes : Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, pos =>
    if pos < stop then
      if byteAt src pos == 92 then
        match escapeStep src pos stop bytes with
        | .next n => scanEscapes src stop bytes fuel n
        | .invalid => true
      else scanEscapes src stop bytes fuel (pos + 1)
    else false

def escapesBad (src : List Nat) (start stop : Nat) (bytes : Bool) : Bool :=
  scanEscapes src stop bytes (stop - start) start

def quoteLen (src : List Nat) (quoteAt stop : Nat) : Nat :=
  let quote := byteAt src quoteAt
  if stop ≥ quoteAt + 6 && byteAt src (quoteAt + 1) == quote && byteAt src (quoteAt + 2) == quote
  then 3 else 1

def stringBad (src : List Nat) (t : Tok) : Bool :=
  let p := stringPrefix src t.start t.stop
  if p.raw then false
  else
    let q := quoteLen src p.quoteAt t.stop
    let s := p.quoteAt + q
    let e := if t.stop ≥ s + q then t.stop - q else s
    escapesBad src s e p.bytes

def stackStep (src : List Nat) (st : List Bool) (t : Tok) : List Bool :=
  if t.kind == .FstringStart || t.kind == .TstringStart then
    (stringPrefix src t.start t.stop).raw :: st
  else if t.kind == .FstringEnd || t.kind == .TstringEnd then st.tail
  else st

def rawAt (src : List Nat) (toks : List Tok) (i : Nat) : Bool :=
  ((toks.take i).foldl (stackStep src) []).headD false

def escapeAt (src : List Nat) (toks : List Tok) (i : Nat) : Bool :=
  match toks[i]? with
  | none => false
  | some t =>
    if t.kind == .String then stringBad src t
    else if t.kind == .FstringMiddle || t.kind == .TstringMiddle then
      !rawAt src toks i && escapesBad src t.start t.stop false
    else false

def intAt (src : List Nat) (toks : List Tok) (i : Nat) : Bool :=
  match toks[i]? with
  | none => false
  | some t =>
    let bs := bytesIn src t.start t.stop
    t.kind == .Number && byteAt src t.start != 48 && bs.all (fun b => isDigit b || b == 95) &&
      decide (4300 < (bs.filter isDigit).length) && bs.any (fun b => isDigit b && b != 48)

structure FieldState where
  bases : List Nat
  braces : Nat
  pending : Bool

def thirdField (s : FieldState) : Bool :=
  match s.bases with
  | [] => false
  | base :: _ => s.braces == base + 3

def debugDelimiter : TokenKind → Bool
  | .Exclamation | .Colon | .Rbrace => true
  | _ => false

def fieldStep (src : List Nat) (s : FieldState) (t : Tok) : Option FieldState :=
  if s.pending && debugDelimiter t.kind then none
  else if t.kind = .Name then
    if constantName src t.start t.stop then none else some { s with pending := false }
  else if t.kind = .FstringStart ∨ t.kind = .TstringStart then
    some ⟨s.braces :: s.bases, s.braces, false⟩
  else if t.kind = .FstringEnd ∨ t.kind = .TstringEnd then
    some ⟨s.bases.tail, s.braces, false⟩
  else if t.kind = .Lbrace then some ⟨s.bases, s.braces + 1, false⟩
  else if t.kind = .Rbrace then some ⟨s.bases, s.braces - 1, false⟩
  else some { s with pending := t.kind == .Equal && thirdField s }

def fieldsBad (src : List Nat) (s : FieldState) : List Tok → Bool
  | [] => false
  | t :: ts =>
    match fieldStep src s t with
    | none => true
    | some next => fieldsBad src next ts

def textIs (src : List Nat) (r : Span) (word : List Nat) : Bool :=
  decide (r.start ≤ r.stop) && decide (r.stop ≤ src.length) && bytesIn src r.start r.stop == word

def wordBytes (s : String) : List Nat := s.toList.map Char.toNat

def isFutureFeature (src : List Nat) (nm : Span) : Bool :=
  ["nested_scopes", "generators", "division", "absolute_import", "with_statement",
    "print_function", "unicode_literals", "barry_as_FLUFL", "generator_stop",
    "annotations"].any (fun w => textIs src nm (wordBytes w))

def futureSpelling (src : List Nat) (nm : Span) (feature : Bool) : Bool :=
  if feature then isFutureFeature src nm else textIs src nm (wordBytes "__future__")

def futureMatches (src : List Nat) (nm : Span) (feature : Bool) : Bool :=
  if (bytesIn src nm.start nm.stop).all isAscii then futureSpelling src nm feature
  else
    let normalized := futureName src nm
    futureSpelling normalized ⟨0, normalized.length⟩ feature

def featureNameOk (src : List Nat) (nm : Span) : Bool :=
  futureMatches src nm true

def isDocstring : Node → Bool
  | .expr (.constant .Str _) _ => true
  | _ => false

def isFutureFrom (src : List Nat) : Node → Bool
  | .importFrom (some m) _ level _ => level == 0 && futureMatches src m false
  | _ => false

def aliasBad (src : List Nat) : Node → Bool
  | .importAlias target _ _ => !featureNameOk src target
  | _ => false

def futureNamesBad (src : List Nat) : Node → Bool
  | .importFrom _ names _ _ => names.any (aliasBad src)
  | _ => false

def futurePrefixStart : List Node → Nat
  | n :: _ => if isDocstring n then 1 else 0
  | [] => 0

def futureBad (src : List Nat) : Node → Bool
  | .module body =>
    ((body.drop (futurePrefixStart body)).takeWhile (isFutureFrom src)).any (futureNamesBad src)
  | _ => false

def isImaginary (src : List Nat) (r : Span) : Bool :=
  decide (r.start < r.stop) && decide (r.stop ≤ src.length) &&
    (byteAt src (r.stop - 1) == 106 || byteAt src (r.stop - 1) == 74)

def isNumberWith (src : List Nat) (imaginary : Bool) : Node → Bool
  | .constant .Number sp => isImaginary src sp == imaginary
  | _ => false

def isRealPart (src : List Nat) : Node → Bool
  | .unaryOp .USub operand _ => isNumberWith src false operand
  | n => isNumberWith src false n

def isAddOrSub : Operator → Bool
  | .Add => true
  | .Sub => true
  | _ => false

def sumBad (src : List Nat) : Node → Bool
  | .binOp left op right _ => isAddOrSub op && !(isRealPart src left && isNumberWith src true right)
  | _ => false

mutual
def complexBad (src : List Nat) : Node → Bool
  | .module body => complexBadList src body
  | .functionDef _ _ body _ _ _ _ => complexBadList src body
  | .asyncFunctionDef _ _ body _ _ _ _ => complexBadList src body
  | .classDef _ _ _ body _ _ _ => complexBadList src body
  | .withStmt _ body _ => complexBadList src body
  | .asyncWithStmt _ body _ => complexBadList src body
  | .forStmt _ _ body orelse _ => complexBadList src body || complexBadList src orelse
  | .asyncForStmt _ _ body orelse _ => complexBadList src body || complexBadList src orelse
  | .whileStmt _ body orelse _ => complexBadList src body || complexBadList src orelse
  | .ifStmt _ body orelse _ => complexBadList src body || complexBadList src orelse
  | .matchStmt _ cases _ => complexBadList src cases
  | .tryStmt body handlers orelse finalbody _ =>
    complexBadList src body || complexBadList src handlers || complexBadList src orelse ||
      complexBadList src finalbody
  | .tryStarStmt body handlers orelse finalbody _ =>
    complexBadList src body || complexBadList src handlers || complexBadList src orelse ||
      complexBadList src finalbody
  | .matchCase pattern _ body _ => complexBad src pattern || complexBadList src body
  | .exceptHandler _ _ body _ => complexBadList src body
  | .matchValue value _ => sumBad src value
  | .matchMapping keys patterns _ _ => keys.any (sumBad src) || complexBadList src patterns
  | .matchClass _ patterns _ kwdPatterns _ =>
    complexBadList src patterns || complexBadList src kwdPatterns
  | .matchSequence patterns _ => complexBadList src patterns
  | .matchOr patterns _ => complexBadList src patterns
  | .matchAs (some pattern) _ _ => complexBad src pattern
  | _ => false

def complexBadList (src : List Nat) : List Node → Bool
  | [] => false
  | n :: ns => complexBad src n || complexBadList src ns
end

end Check

def mixedBytes (src : List Nat) (toks : List Tok) : Prop :=
  ∃ i, i < toks.length ∧ Check.mixedAt src toks i = true

def conversion (src : List Nat) (toks : List Tok) : Prop :=
  ∃ i, i < toks.length ∧ Check.conversionAt src toks i = true

def escape (src : List Nat) (toks : List Tok) : Prop :=
  ∃ i, i < toks.length ∧ Check.escapeAt src toks i = true

def intTooLong (src : List Nat) (toks : List Tok) : Prop :=
  ∃ i, i < toks.length ∧ Check.intAt src toks i = true

def invalidField (src : List Nat) (toks : List Tok) : Prop :=
  Check.fieldsBad src ⟨[], 0, false⟩ toks = true

def futureFeature (src : List Nat) (n : Node) : Prop := Check.futureBad src n = true

def complexPart (src : List Nat) (n : Node) : Prop := Check.complexBad src n = true

instance (src : List Nat) (toks : List Tok) : Decidable (mixedBytes src toks) := by
  unfold mixedBytes; infer_instance

instance (src : List Nat) (toks : List Tok) : Decidable (conversion src toks) := by
  unfold conversion; infer_instance

instance (src : List Nat) (toks : List Tok) : Decidable (escape src toks) := by
  unfold escape; infer_instance

instance (src : List Nat) (toks : List Tok) : Decidable (intTooLong src toks) := by
  unfold intTooLong; infer_instance

instance (src : List Nat) (toks : List Tok) : Decidable (invalidField src toks) := by
  unfold invalidField; infer_instance

instance (src : List Nat) (n : Node) : Decidable (futureFeature src n) := by
  unfold futureFeature; infer_instance

instance (src : List Nat) (n : Node) : Decidable (complexPart src n) := by
  unfold complexPart; infer_instance

def check (src : List Nat) (toks : List Tok) (n : Node) : Option CheckError :=
  if mixedBytes src toks then some .mixedBytes
  else if conversion src toks then some .conversion
  else if escape src toks then some .escape
  else if intTooLong src toks then some .intTooLong
  else if Spec.invalidField src toks then some .invalidField
  else if futureFeature src n then some .futureFeature
  else if complexPart src n then some .complexPart
  else none

end Spec
