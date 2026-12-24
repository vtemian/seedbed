import Spec.TypeScript.Grammar

namespace Spec.TypeScript.Initial.Examples

private def file (text : String) (mode : Mode := .ts) (depth : Nat := 32) : Reply Node :=
  parse (ascii text) mode depth

private def emptyFile (text : String) : Bool :=
  match file text with
  | .hit (.mk s (.sourceFile ⟨items, [], false⟩ (.mk e .endOfFileToken))) p ⟨[t], _⟩ =>
    p == text.length && s == ⟨0, p⟩ && items == ⟨0, 0⟩ && e == ⟨p, p⟩ &&
      t.kind == .eof && t.span == e && rebuild (ascii text) [t] == ascii text
  | _ => false

example : emptyFile "" = true := by decide +kernel
example : emptyFile " //x\n" = true := by decide +kernel
example : emptyFile "/*\x00*/" = true := by decide +kernel

example : (match file "if (ok) /x/g.test(s);" with
    | .hit (.mk _ (.sourceFile ⟨_, [.mk s (.ifStatement cond
        (.mk yes (.expressionStatement (.mk call (.callExpression (.mk _ (.propertyAccessExpression
          (.mk re .regularExpressionLiteral) _)) none _)))) none)], _⟩ _)) 21 trace =>
      s == ⟨0, 21⟩ && cond.span == ⟨4, 6⟩ && yes == ⟨8, 21⟩ && call == ⟨8, 20⟩ &&
        re == ⟨8, 12⟩ && (trace.tokens.filter (·.goal == .regex)).map Token.span == [re]
    | _ => false) = true := by decide +kernel

example : (match file "const n = a >> b; f(ok) / x / g;\n" with
    | .hit (.mk s (.sourceFile ⟨items, [.mk a (.variableStatement _),
        .mk b (.expressionStatement expr)], false⟩ (.mk e .endOfFileToken))) 33 trace =>
      s == ⟨0, 33⟩ && items == ⟨0, 32⟩ && a == ⟨0, 17⟩ && b == ⟨18, 32⟩ &&
        expr.span == ⟨18, 31⟩ && e == ⟨33, 33⟩ && trace.tokens.all (·.goal == .normal) &&
        (trace.tokens.filter (·.kind == .slash)).map Token.span == [⟨24, 25⟩, ⟨28, 29⟩] &&
        (trace.tokens.filter (·.kind == .rightShift)).map Token.span == [⟨12, 14⟩]
    | _ => false) = true := by decide +kernel

example : (match file "const box: Box<Box<number>> = value;" with
    | .hit _ 36 trace =>
      (trace.tokens.filter (·.kind == .greater)).map (fun t => (t.goal, t.span)) ==
        [(.typeDelimiter, ⟨25, 26⟩), (.typeDelimiter, ⟨26, 27⟩)]
    | _ => false) = true := by decide +kernel

example : (match file "const view = <Box<T> x={id<T>(a)} />;" .tsx with
    | .hit _ 37 trace =>
      trace.marks.any (fun m => decide (m.rule = .jsx_self_closing_element) && m.stop == 36)
    | _ => false) = true := by decide +kernel

private def failure : Reply Node → Option Failure
  | .fail reason => some reason
  | .hit _ _ _ => none

example : failure (file "const x = 1; )") = some (.syntaxError 13) := by decide +kernel
example : failure (file "f(); )") = some (.syntaxError 5) := by decide +kernel
example : failure (file "a b;") = some (.syntaxError 1) := by decide +kernel
example : failure (file "if (ok)") = some (.syntaxError 7) := by decide +kernel
example : failure (file "const y: A<B = x;") = some (.syntaxError 10) := by decide +kernel
example : failure (file "<A />;" .ts) = some (.syntaxError 0) := by decide +kernel
example : failure (file "const v = <A x={a />;" .tsx) = some (.syntaxError 19) := by decide +kernel
example : failure (file "if (ok) /x;") = some (.lexical ⟨.unterminatedRegex, 8⟩) := by decide +kernel
example : failure (file "f<T" .ts 9) = some .exhausted := by decide +kernel

example : failure (parse (ascii "x; //" ++ [0xE2, 0x82]) .ts 32) =
    some (.lexical ⟨.invalidUtf8, 5⟩) := by decide +kernel
example : failure (parse (ascii ") /*" ++ [0x80] ++ ascii "*/") .tsx 32) =
    some (.lexical ⟨.invalidUtf8, 4⟩) := by decide +kernel
example : failure (parse (ascii "x;" ++ [0xFF]) .tsx 0) =
    some (.lexical ⟨.invalidUtf8, 2⟩) := by decide +kernel

private def commits (text : String) (mode : Mode) (rule : Rule) : Bool :=
  match file text mode with
  | .hit _ pos trace => pos == text.length && trace.marks.any (fun m => decide (m.rule = rule))
  | .fail _ => false

example : commits "const a: Box<//x\nT> = x;" .ts .type_arguments = true := by decide +kernel
example : commits "const a = <//x\nT,>(v:T)=>v;" .ts .arrow_function = true := by decide +kernel
example : commits "f<//x\nT>(x);" .ts .type_arguments = true := by decide +kernel

example : failure (file "const a: Box<//x\nT> = x;" .tsx) =
    some (.syntaxError 12) := by decide +kernel
example : failure (file "const a = <//x\nT,>(v:T)=>v;" .tsx) =
    some (.syntaxError 9) := by decide +kernel
example : failure (file "f<//x\nT>(x);" .tsx) = some (.syntaxError 1) := by decide +kernel
example : failure (file "<A<//x\nT>/>;" .tsx) = some (.syntaxError 0) := by decide +kernel
example : failure (file "<//x\nA/>;" .tsx) = some (.syntaxError 0) := by decide +kernel

example : commits "const a: Box< //x\nT> = x;" .tsx .type_arguments = true := by decide +kernel
example : commits "const a = </*x*/T,>(v:T)=>v;" .tsx .arrow_function = true := by decide +kernel
example : commits "f< /*x*/T>(x);" .tsx .type_arguments = true := by decide +kernel
example : commits "<A</*x*/T>/>;" .tsx .type_arguments = true := by decide +kernel
example : commits "< //x\nA/>;" .tsx .jsx_self_closing_element = true := by decide +kernel

end Spec.TypeScript.Initial.Examples
