import Spec.TypeScript.Rules.Expressions
import Spec.TypeScript.Eval

namespace Spec.TypeScript.Initial.JsxExamples

private def parse (text : String) (mode : Mode := .tsx) : Reply Node :=
  run expressionGrammar (ascii text) 32 .expression (.root mode) 0

private def oneType (s : Span) : Items Node → Bool
  | ⟨span, [.mk t (.typeReference (.mk n .identifier) none)], false⟩ =>
    span == s && t == s && n == s
  | _ => false

private def genericCallAttribute : Node → Bool
  | .mk a (.jsxAttribute (.mk n .identifier) (.mk e (.jsxExpression
      (.mk c (.callExpression (.mk f .identifier) (some types) ⟨args, [.mk x .identifier], false⟩))))) =>
    a == ⟨8, 20⟩ && n == ⟨8, 9⟩ && e == ⟨10, 20⟩ && c == ⟨11, 19⟩ &&
      f == ⟨11, 13⟩ && oneType ⟨14, 15⟩ types && args == ⟨17, 18⟩ && x == args
  | _ => false

example : (match parse "<Box<T> x={id<T>(a)} />" with
    | .hit (.mk s (.jsxSelfClosingElement (.mk tag .identifier) (some types)
        (.mk attrs (.jsxAttributes ⟨props, [a], false⟩)))) 23 trace =>
      s == ⟨0, 23⟩ && tag == ⟨1, 4⟩ && oneType ⟨5, 6⟩ types && attrs == ⟨8, 20⟩ &&
        props == ⟨7, 20⟩ && genericCallAttribute a && trace.tokens.map Token.goal ==
          [.jsxTag, .jsxTag, .typeDelimiter, .normal, .typeDelimiter, .jsxTag, .jsxTag, .jsxTag,
           .normal, .typeDelimiter, .normal, .typeDelimiter, .normal, .normal, .normal, .normal,
           .jsxTag, .jsxTag]
    | _ => false) = true := by decide +kernel

private def emptyTag (text : String) (stop : Nat) : Bool :=
  match parse text with
  | .hit (.mk _ (.jsxSelfClosingElement (.mk name .identifier) none
      (.mk attrs (.jsxAttributes ⟨props, [], false⟩)))) pos _ =>
    pos == text.length && name == ⟨1, stop⟩ && attrs == ⟨stop, stop⟩ && props == attrs
  | _ => false

example : emptyTag "<a-b />" 4 = true := by decide +kernel
example : emptyTag "<if/>" 3 = true := by decide +kernel

example : (match parse "<A\n<T> />" with
    | .hit (.mk _ (.jsxSelfClosingElement _ (some types) _)) 9 _ => oneType ⟨4, 5⟩ types
    | _ => false) = true := by decide +kernel

example : (match parse "<A x={a >> b}/>>> y" with
    | .hit (.mk _ (.binaryExpression lhs (.mk op .greaterThanGreaterThanToken) _)) 19 trace =>
      lhs.span == ⟨0, 15⟩ && op == ⟨15, 17⟩ &&
        (trace.tokens.filter (·.kind == .rightShift)).map Token.span == [⟨8, 10⟩, op]
    | _ => false) = true := by decide +kernel

private def failure : Reply Node → Option Failure
  | .fail reason => some reason
  | .hit _ _ _ => none

example : failure (parse "<A />" .ts) = some .miss := by decide +kernel
example : failure (parse "<A x={a") = some .miss := by decide +kernel
example : failure (parse "<A x={a />") = some (.syntaxError 9) := by decide +kernel

private def complete (s : String) : Bool :=
  match parse s with
  | .hit _ pos _ => pos == s.length
  | .fail _ => false

example : complete "<A/>.x" = false := by decide +kernel
example : complete "<A/>()" = false := by decide +kernel
example : complete "<A/><T>()" = false := by decide +kernel
example : complete "f(<A/>.x)" = false := by decide +kernel
example : complete "(<A/>).x" = true := by decide +kernel
example : complete "(<A/>)()" = true := by decide +kernel
example : complete "(<A/>)<T>()" = true := by decide +kernel
example : complete "f((<A/>).x)" = true := by decide +kernel
example : complete "<A/> / x" = true := by decide +kernel
example : complete "<A/> >> x" = true := by decide +kernel

end Spec.TypeScript.Initial.JsxExamples
