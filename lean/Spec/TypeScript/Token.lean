import Spec.TypeScript.Source

namespace Spec.TypeScript

structure Span where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def Span.bytes (s : Span) (src : Source) : Source :=
  (src.drop s.start).take (s.stop - s.start)

inductive TriviaKind where
  | space | lineTerminator | lineComment | blockComment (hasLineBreak : Bool) | hashbang
  deriving DecidableEq, Repr

structure Trivia where
  kind : TriviaKind
  span : Span
  deriving DecidableEq, Repr

def Trivia.hasLineBreak (t : Trivia) : Bool :=
  match t.kind with
  | .lineTerminator => true
  | .blockComment b => b
  | .space | .lineComment | .hashbang => false

inductive Mode where
  | ts | tsx
  deriving DecidableEq, Repr

inductive Goal where
  | normal | regex | typeDelimiter | jsxTag
  | templateStart | templateContinuation | taggedTemplateContinuation
  | jsxChild | jsxAttribute | jsdocNamepath
  deriving DecidableEq, Repr

inductive TokenKind where
  | identifier | privateIdentifier | numericLiteral | bigIntLiteral | stringLiteral | regex
  | kwBreak | kwCase | kwCatch | kwClass | kwConst | kwContinue | kwDebugger | kwDefault
  | kwDelete | kwDo | kwElse | kwEnum | kwExport | kwExtends | kwFalse | kwFinally | kwFor
  | kwFunction | kwIf | kwImport | kwIn | kwInstanceof | kwNew | kwNull | kwReturn | kwSuper
  | kwSwitch | kwThis | kwThrow | kwTrue | kwTry | kwTypeof | kwVar | kwVoid | kwWhile | kwWith
  | kwImplements | kwInterface | kwLet | kwPackage | kwPrivate | kwProtected | kwPublic | kwStatic
  | kwYield
  | kwAbstract | kwAccessor | kwAs | kwAsserts | kwAssert | kwAny | kwAsync | kwAwait | kwBoolean
  | kwConstructor | kwDeclare | kwGet | kwInfer | kwIntrinsic | kwIs | kwKeyof | kwModule
  | kwNamespace | kwNever | kwOut | kwReadonly | kwRequire | kwNumber | kwObject | kwSatisfies
  | kwSet | kwString | kwSymbol | kwType | kwUndefined | kwUnique | kwUnknown | kwUsing | kwFrom
  | kwGlobal | kwBigint | kwOverride | kwOf | kwDefer
  | leftParen | rightParen | leftBrace | rightBrace | leftBracket | rightBracket
  | comma | colon | semicolon | dot | ellipsis | question | questionDot | at | backtick | hash
  | less | lessSlash | greater | lessEqual | greaterEqual
  | equalEqual | notEqual | strictEqual | strictNotEqual | arrow
  | plus | minus | star | power | slash | percent | increment | decrement
  | leftShift | rightShift | unsignedRightShift | ampersand | bar | caret | bang | tilde
  | logicalAnd | logicalOr | nullish
  | equal | plusAssign | minusAssign | starAssign | powerAssign | slashAssign | percentAssign
  | leftShiftAssign | rightShiftAssign | unsignedRightShiftAssign
  | ampersandAssign | barAssign | caretAssign | logicalAndAssign | logicalOrAssign | nullishAssign
  | noSubstitutionTemplateLiteral | templateHead | templateMiddle | templateTail
  | jsxText | jsxTextAllWhiteSpaces | jsdocNamepath
  | eof
  deriving DecidableEq, Repr

structure TokenFlags where
  fixed : Bool
  braced : Bool
  deriving DecidableEq, Repr

def TokenFlags.plain : TokenFlags := ⟨false, false⟩

structure Token where
  kind : TokenKind
  span : Span
  leading : List Trivia
  goal : Goal
  flags : TokenFlags
  deriving DecidableEq, Repr

def Token.precedingLineBreak (t : Token) : Bool := t.leading.any Trivia.hasLineBreak

def Token.spans (t : Token) : List Span := t.leading.map Trivia.span ++ [t.span]

inductive DiagnosticKind where
  | invalidPosition | invalidUtf8 | unexpectedByte | unterminatedComment | unterminatedRegex | leadingZero
  | misplacedHashbang | conflictMarker | unexpectedEndOfText | unterminatedUnicodeEscape
  | numericSeparator | consecutiveNumericSeparators
  | digitExpected | binaryDigitExpected | octalDigitExpected | hexDigitExpected
  | legacyOctal
  | identifierAfterNumber | bigintExponent | bigintFraction
  | unterminatedString | unicodeOutOfRange | legacyOctalEscape | nonOctalDecimalEscape
  | unterminatedTemplate
  | unexpectedJsxRightBrace | unexpectedJsxGreater
  | nonTextFile
  deriving DecidableEq, Repr

structure Diagnostic where
  kind : DiagnosticKind
  offset : Nat
  deriving DecidableEq, Repr

inductive ScanResult where
  | ok (token : Token)
  | error (diagnostic : Diagnostic)
  deriving DecidableEq, Repr

def Covers (n : Nat) : Nat → Nat → List Span → Prop
  | p, q, [] => p = q ∧ q ≤ n
  | p, q, s :: ss => s.start = p ∧ p ≤ s.stop ∧ Covers n s.stop q ss

theorem Covers.append {n p q r : Nat} {xs ys : List Span}
    (hx : Covers n p q xs) (hy : Covers n q r ys) : Covers n p r (xs ++ ys) := by
  induction xs generalizing p with
  | nil => exact hx.1.symm ▸ hy
  | cons s ss ih => exact ⟨hx.1, hx.2.1, ih hx.2.2⟩

theorem Covers.bounds {n p q : Nat} {ss : List Span} (h : Covers n p q ss) :
    p ≤ q ∧ q ≤ n := by
  induction ss generalizing p with
  | nil => exact ⟨Nat.le_of_eq h.1, h.2⟩
  | cons s ss ih =>
    obtain ⟨ha, hb⟩ := ih h.2.2
    exact ⟨Nat.le_trans h.2.1 ha, hb⟩

theorem Covers.rebuild {src : Source} {p q : Nat} {spans : List Span}
    (h : Covers src.length p q spans) :
    spans.flatMap (·.bytes src) ++ src.drop q = src.drop p := by
  induction spans generalizing p with
  | nil => simp [h.1]
  | cons s ss ih =>
    obtain ⟨hs, he, htail⟩ := h
    rw [List.flatMap_cons, List.append_assoc, ih htail, Span.bytes, hs]
    have hd : (src.drop p).drop (s.stop - p) = src.drop s.stop := by
      rw [List.drop_drop, Nat.add_sub_of_le he]
    rw [← hd, List.take_append_drop]

def rebuild (src : Source) (trace : List Token) : Source :=
  (trace.flatMap Token.spans).flatMap (·.bytes src)

theorem trace_rebuilds_source (src : Source) (trace : List Token)
    (h : Covers src.length 0 src.length (trace.flatMap Token.spans)) :
    rebuild src trace = src := by
  simpa [rebuild] using h.rebuild

def Token.ValidAt (n p : Nat) (t : Token) : Prop :=
  Covers n p t.span.stop t.spans ∧
  (∀ a ∈ t.leading, a.span.start < a.span.stop) ∧
  if t.kind = .eof then t.span = ⟨n, n⟩ else t.span.start < t.span.stop

inductive FileTrace (n : Nat) : Nat → List Token → Prop where
  | eof {p t} : Token.ValidAt n p t → t.kind = .eof → FileTrace n p [t]
  | cons {p t rest} : Token.ValidAt n p t → t.kind ≠ .eof →
      FileTrace n t.span.stop rest → FileTrace n p (t :: rest)

theorem FileTrace.covers {n p : Nat} {ts : List Token} (h : FileTrace n p ts) :
    Covers n p n (ts.flatMap Token.spans) := by
  induction h with
  | @eof p t hv he =>
    have hs : t.span = ⟨n, n⟩ := by simpa [he] using hv.2.2
    simpa [hs] using hv.1
  | cons hv _ _ ih => exact hv.1.append ih

theorem FileTrace.rebuild {src : Source} {ts : List Token} (h : FileTrace src.length 0 ts) :
    Spec.TypeScript.rebuild src ts = src :=
  trace_rebuilds_source src ts h.covers

example : FileTrace 5 0 [⟨.eof, ⟨5, 5⟩, [⟨.blockComment true, ⟨0, 5⟩⟩], .normal, .plain⟩] := by
  apply FileTrace.eof
  · simp [Token.ValidAt, Token.spans, Covers]
  · rfl

example : Token.precedingLineBreak
    ⟨.eof, ⟨5, 5⟩, [⟨.blockComment true, ⟨0, 5⟩⟩], .normal, .plain⟩ = true := by decide

example : Token.precedingLineBreak
    ⟨.eof, ⟨4, 4⟩, [⟨.blockComment false, ⟨0, 4⟩⟩], .normal, .plain⟩ = false := by decide

example : rebuild [120, 10]
    [⟨.identifier, ⟨0, 1⟩, [], .normal, .plain⟩,
     ⟨.eof, ⟨2, 2⟩, [⟨.lineTerminator, ⟨1, 2⟩⟩], .normal, .plain⟩]
    = [120, 10] := by decide

example : ¬ Covers 3 0 3 [⟨0, 1⟩, ⟨2, 3⟩] := by simp [Covers]

example : ¬ Covers 3 0 3 [⟨0, 2⟩, ⟨1, 3⟩] := by simp [Covers]

end Spec.TypeScript
