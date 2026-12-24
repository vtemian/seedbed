import Spec.TypeScript.Lexical.Ascii
import Spec.TypeScript.Lexical.JSDocPath
import Spec.TypeScript.Lexical.JsxAttributeString
import Spec.TypeScript.Lexical.JsxToken
import Spec.TypeScript.Lexical.Leading
import Spec.TypeScript.Lexical.NameToken
import Spec.TypeScript.Lexical.NumericLiteral
import Spec.TypeScript.Lexical.Punctuator
import Spec.TypeScript.Lexical.RegexpLiteral
import Spec.TypeScript.Lexical.StringToken
import Spec.TypeScript.Lexical.TemplateToken

namespace Spec.TypeScript.Initial

def ascii (text : String) : Source := text.toList.map Char.toNat

def nameLead (byte : Nat) : Bool :=
  nameStart byte || byte == 35 || byte == 92 || 128 ≤ byte

abbrev Lexeme := Except Diagnostic (TokenKind × Nat)

def numberLead (src : Source) (first : ByteStep) : Bool :=
  digit first.value || (first.value == 46 && src[first.next]?.any digit)

def numberLexeme (src : Source) (pos : Nat) : Lexeme :=
  match numericLiteral src pos with
  | .error d => .error d
  | .ok none => .error ⟨.unexpectedByte, pos⟩
  | .ok (some n) => .ok (if n.bigint then .bigIntLiteral else .numericLiteral, n.stop)

def regexpLexeme (src : Source) (pos : Nat) : Lexeme :=
  match regexpLiteral src pos with
  | .error d => .error d
  | .ok none => .error ⟨.unexpectedByte, pos⟩
  | .ok (some r) => .ok (.regex, r.span.stop)

def symbol (src : Source) (pos : Nat) (first : ByteStep) (goal : Goal) (mode : Mode) : Lexeme :=
  if first.value = 47 ∧ goal = .regex then regexpLexeme src pos
  else match (punctuatorAfter src first mode).map (contextualHit first.next goal) with
    | some hit => .ok hit
    | none => .error ⟨.unexpectedByte, pos⟩

def lexeme (src : Source) (pos : Nat) (goal : Goal) (mode : Mode) : FlaggedLexeme :=
  match readByte src pos with
  | none => .ok (.eof, pos, .plain)
  | some first =>
    if nameLead first.value then nameLexeme src pos first (goal == .jsxTag)
    else if stringLead first.value then stringLexeme src pos
    else if templateLead first.value goal then templateLexeme src pos (first.value == 125) goal
    else (if numberLead src first then numberLexeme src pos else symbol src pos first goal mode).map
      fun (kind, stop) => (kind, stop, .plain)

def jsdocPathOrdinary (src : Source) (pos : Nat) (mode : Mode) : FlaggedLexeme :=
  match leading src pos with
  | .error d => .error d
  | .ok (_, start) => lexeme src start .normal mode

def jsdocPathFirst (src : Source) (pos : Nat) (mode : Mode) : FlaggedLexeme :=
  match leading src pos with
  | .error d => .error d
  | .ok (items, start) =>
    match lexeme src start .normal mode with
    | .error d => .error d
    | .ok (kind, stop, flags) =>
      if kind == .star && items.any Trivia.hasLineBreak then jsdocPathOrdinary src stop mode
      else .ok (kind, stop, flags)

def jsdocPathEnd (src : Source) (pos : Nat) (mode : Mode) : Except Diagnostic Nat :=
  match jsdocPathFirst src pos mode with
  | .error d => .error d
  | .ok (kind, stop, _) =>
    if kind == .comma || kind == .rightBrace || kind == .eof then .ok pos
    else jsdocPathRun src stop .outside

def jsdocNamepathLexeme (src : Source) (start : Nat) (mode : Mode) : FlaggedLexeme :=
  match lexeme src start .normal mode with
  | .error d => .error d
  | .ok (kind, stop, flags) =>
    if kind = .kwModule then
      match jsdocPathEnd src stop mode with
      | .error d => .error d
      | .ok last => .ok (.jsdocNamepath, last, flags)
    else .ok (kind, stop, flags)

def goalLexeme (src : Source) (pos start : Nat) (goal : Goal) (mode : Mode) : FlaggedLexeme :=
  if goal = .jsxChild then jsxChildLexeme src start
  else if goal = .jsxAttribute ∧ pos = start then
    match jsxAttributeString src start with
    | .error d => .error d
    | .ok (some s) => .ok (.stringLiteral, s.stop, .plain)
    | .ok none => lexeme src start goal mode
  else if goal = .jsdocNamepath then jsdocNamepathLexeme src start mode
  else lexeme src start goal mode

example : goalLexeme (ascii "<A> // </A>") 3 3 .jsxChild .tsx =
    .ok (.jsxText, 7, .plain) := by cbv
example : goalLexeme (ascii "<A>\r\n {x}") 3 3 .jsxChild .tsx =
    .ok (.jsxTextAllWhiteSpaces, 6, .plain) := by cbv
example : goalLexeme (ascii "</*") 0 0 .jsxChild .tsx = .ok (.lessSlash, 2, .plain) := by cbv
example : goalLexeme (ascii "'\\u{41}'") 0 0 .jsxAttribute .tsx =
    .ok (.stringLiteral, 8, .plain) := by cbv
example : goalLexeme (ascii " '\\u{41}'") 0 1 .jsxAttribute .tsx =
    .ok (.stringLiteral, 9, ⟨false, true⟩) := by cbv
example : goalLexeme (ascii "{x}") 0 0 .jsxAttribute .tsx =
    .ok (.leftBrace, 1, .plain) := by cbv
example : goalLexeme (ascii ">>") 0 0 .jsxAttribute .tsx =
    .ok (.greater, 1, .plain) := by cbv

def scanLeading (src : Source) (pos : Nat) (goal : Goal) : Except Diagnostic (List Trivia × Nat) :=
  if goal = .jsxChild then .ok ([], pos) else leading src pos

def scan (src : Source) (pos : Nat) (goal : Goal) (mode : Mode) : ScanResult :=
  if src.length < pos then .error ⟨.invalidPosition, pos⟩
  else match scanLeading src pos goal with
    | .error d => .error d
    | .ok (items, start) =>
      match goalLexeme src pos start goal mode with
      | .error d => .error d
      | .ok (kind, stop, flags) => .ok ⟨kind, ⟨start, stop⟩, items, goal, flags⟩

example : scan (ascii "<A> // </A>") 3 .jsxChild .tsx =
    .ok ⟨.jsxText, ⟨3, 7⟩, [], .jsxChild, .plain⟩ := by decide +kernel
example : scan (ascii "<A>{/*x*/} /*y*/</A>") 10 .jsxChild .tsx =
    .ok ⟨.jsxText, ⟨10, 16⟩, [], .jsxChild, .plain⟩ := by decide +kernel
example : scan (ascii "<A p='\\8'/>") 5 .jsxAttribute .tsx =
    .ok ⟨.stringLiteral, ⟨5, 9⟩, [], .jsxAttribute, .plain⟩ := by decide +kernel
example : scan (ascii "<A p= '\\8'/>") 5 .jsxAttribute .tsx =
    .error ⟨.nonOctalDecimalEscape, 7⟩ := by decide +kernel

example : scan (ascii "/x/g") 0 .normal .ts =
    .ok ⟨.slash, ⟨0, 1⟩, [], .normal, .plain⟩ := by with_unfolding_all rfl
example : scan (ascii "/x/g") 0 .regex .ts =
    .ok ⟨.regex, ⟨0, 4⟩, [], .regex, .plain⟩ := by with_unfolding_all rfl
example : scan (ascii "/x\n/") 0 .regex .ts = .error ⟨.unterminatedRegex, 0⟩ := by with_unfolding_all rfl
example : scan (ascii "/*x*/ /=x/g;") 0 .normal .ts =
    .ok ⟨.slashAssign, ⟨6, 8⟩, [⟨.blockComment false, ⟨0, 5⟩⟩, ⟨.space, ⟨5, 6⟩⟩], .normal, .plain⟩ := by decide +kernel
example : scan (ascii "/*x*/ /=x/g;") 0 .regex .ts =
    .ok ⟨.regex, ⟨6, 11⟩, [⟨.blockComment false, ⟨0, 5⟩⟩, ⟨.space, ⟨5, 6⟩⟩], .regex, .plain⟩ := by decide +kernel
example : scan (ascii "/[/]\\/b/i") 0 .regex .tsx =
    .ok ⟨.regex, ⟨0, 9⟩, [], .regex, .plain⟩ := by decide +kernel
example : scan (ascii "x=/[/") 2 .regex .tsx =
    .error ⟨.unterminatedRegex, 2⟩ := by decide +kernel
example : scan (ascii "T>>") 1 .normal .ts =
    .ok ⟨.rightShift, ⟨1, 3⟩, [], .normal, .plain⟩ := by with_unfolding_all rfl
example : scan (ascii "T>>") 1 .typeDelimiter .ts =
    .ok ⟨.greater, ⟨1, 2⟩, [], .typeDelimiter, .plain⟩ := by with_unfolding_all rfl
example : scan (ascii "<a-b/>") 1 .jsxTag .tsx =
    .ok ⟨.identifier, ⟨1, 4⟩, [], .jsxTag, .plain⟩ := by with_unfolding_all rfl
example : scan (ascii "=>") 0 .normal .ts =
    .ok ⟨.arrow, ⟨0, 2⟩, [], .normal, .plain⟩ := by with_unfolding_all rfl
example : scan (ascii "if2") 0 .normal .ts =
    .ok ⟨.identifier, ⟨0, 3⟩, [], .normal, .plain⟩ := by with_unfolding_all rfl
example : scan (ascii "/*a*/12") 0 .normal .ts =
    .ok ⟨.numericLiteral, ⟨5, 7⟩, [⟨.blockComment false, ⟨0, 5⟩⟩], .normal, .plain⟩ := by decide +kernel
example : scan (ascii "//x\n") 0 .normal .ts =
    .ok ⟨.eof, ⟨4, 4⟩, [⟨.lineComment, ⟨0, 3⟩⟩, ⟨.lineTerminator, ⟨3, 4⟩⟩], .normal, .plain⟩ := by with_unfolding_all rfl
example : scan [] 1 .normal .ts = .error ⟨.invalidPosition, 1⟩ := by with_unfolding_all rfl

example : scan (ascii " 00") 0 .normal .ts = .error ⟨.legacyOctal, 1⟩ := by decide +kernel
example : scan (ascii "x=08") 2 .normal .tsx = .error ⟨.leadingZero, 2⟩ := by decide +kernel
example : scan (ascii "1.f()") 0 .normal .ts = .error ⟨.identifierAfterNumber, 2⟩ := by decide +kernel
example : scan (ascii "10.5") 0 .normal .tsx =
    .ok ⟨.numericLiteral, ⟨0, 4⟩, [], .normal, .plain⟩ := by decide +kernel
example : scan (ascii "1..f()") 2 .normal .ts =
    .ok ⟨.dot, ⟨2, 3⟩, [], .normal, .plain⟩ := by decide +kernel
example : scan (ascii "0xAB_CDn") 0 .jsxTag .tsx =
    .ok ⟨.bigIntLiteral, ⟨0, 8⟩, [], .jsxTag, .plain⟩ := by decide +kernel
example : scan (ascii "0 .f()") 0 .normal .ts =
    .ok ⟨.numericLiteral, ⟨0, 1⟩, [], .normal, .plain⟩ := by decide +kernel

example : scan (ascii "/*a*/'\\u0041';") 0 .normal .ts =
    .ok ⟨.stringLiteral, ⟨5, 13⟩, [⟨.blockComment false, ⟨0, 5⟩⟩], .normal, ⟨true, false⟩⟩ := by decide +kernel
example : scan (ascii "\n\"\\u{62}\"") 0 .regex .tsx =
    .ok ⟨.stringLiteral, ⟨1, 9⟩, [⟨.lineTerminator, ⟨0, 1⟩⟩], .regex, ⟨false, true⟩⟩ := by decide +kernel
example : scan (ascii "x='a'/>") 2 .jsxTag .tsx =
    .ok ⟨.stringLiteral, ⟨2, 5⟩, [], .jsxTag, .plain⟩ := by decide +kernel
example : scan (ascii " '\\x0'") 0 .typeDelimiter .ts = .error ⟨.hexDigitExpected, 5⟩ := by decide +kernel
example : scan (ascii "/*a*/\"x\r") 0 .normal .tsx = .error ⟨.unterminatedString, 7⟩ := by decide +kernel

example : scan (ascii "`${`${x}`}${y}`") 3 .templateStart .ts =
    .ok ⟨.templateHead, ⟨3, 6⟩, [], .templateStart, .plain⟩ := by decide +kernel
example : scan (ascii "`${`${x}`}${y}`") 7 .templateContinuation .ts =
    .ok ⟨.templateTail, ⟨7, 9⟩, [], .templateContinuation, .plain⟩ := by decide +kernel
example : scan (ascii "`${`${x}`}${y}`") 9 .templateContinuation .ts =
    .ok ⟨.templateMiddle, ⟨9, 12⟩, [], .templateContinuation, .plain⟩ := by decide +kernel
example : scan (ascii "/*a*/}\\8`") 0 .templateContinuation .tsx =
    .error ⟨.nonOctalDecimalEscape, 6⟩ := by decide +kernel
example : scan (ascii "/*a*/}\\8`") 0 .taggedTemplateContinuation .tsx =
    .ok ⟨.templateTail, ⟨5, 9⟩, [⟨.blockComment false, ⟨0, 5⟩⟩],
      .taggedTemplateContinuation, .plain⟩ := by decide +kernel

example : scan (ascii "<//x\nT>") 0 .typeDelimiter .ts =
    .ok ⟨.less, ⟨0, 1⟩, [], .typeDelimiter, .plain⟩ := by decide +kernel
example : scan (ascii "<//x\nT>") 0 .typeDelimiter .tsx =
    .ok ⟨.lessSlash, ⟨0, 2⟩, [], .typeDelimiter, .plain⟩ := by decide +kernel
example : scan (ascii "</*x*/T>") 0 .typeDelimiter .tsx =
    .ok ⟨.less, ⟨0, 1⟩, [], .typeDelimiter, .plain⟩ := by decide +kernel
example : scan (ascii "x</") 1 .jsxTag .tsx =
    .ok ⟨.lessSlash, ⟨1, 3⟩, [], .jsxTag, .plain⟩ := by decide +kernel

example : scan (ascii "...5") 0 .normal .ts =
    .ok ⟨.ellipsis, ⟨0, 3⟩, [], .normal, .plain⟩ := by decide +kernel
example : scan (ascii "?.3") 0 .normal .tsx =
    .ok ⟨.question, ⟨0, 1⟩, [], .normal, .plain⟩ := by decide +kernel
example : scan (ascii "?.3") 1 .normal .tsx =
    .ok ⟨.numericLiteral, ⟨1, 3⟩, [], .normal, .plain⟩ := by decide +kernel
example : scan (ascii "T>>>=") 1 .normal .ts =
    .ok ⟨.unsignedRightShiftAssign, ⟨1, 5⟩, [], .normal, .plain⟩ := by decide +kernel
example : scan (ascii "T>>>=") 1 .typeDelimiter .ts =
    .ok ⟨.greater, ⟨1, 2⟩, [], .typeDelimiter, .plain⟩ := by decide +kernel
example : scan (ascii "T>>>=") 2 .normal .ts =
    .ok ⟨.rightShiftAssign, ⟨2, 5⟩, [], .normal, .plain⟩ := by decide +kernel

end Spec.TypeScript.Initial
