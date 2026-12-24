import Spec.TypeScript.Delimited
import Spec.TypeScript.Separated

namespace Spec.TypeScript.Initial.ListExamples

private abbrev Probe := Form (fun _ => Token) .type_arguments

private def probe {α : Type} (text : String) (term : Probe α) : Reply α :=
  eval (ascii text) (fun r _ _ => .fail (.pending r)) (.root .ts) 0 term

private def brackets (text : String) (empty : Bool := true) (trailing : Bool := true) :
    Reply (Enclosed (Items Token)) :=
  probe text (.delimited (tok .leftBracket)
    (.commaItems (tok .identifier) empty trailing) (tok .rightBracket))

private def shape : Reply (Enclosed (Items Token)) → Option (Span × Span × List Span × Bool × Nat)
  | .fail _ => none
  | .hit e stop _ =>
    some (e.span, e.value.span, e.value.values.map Token.span, e.value.trailingComma, stop)

private def failure {α : Type} : Reply α → Option Failure
  | .fail reason => some reason
  | .hit .. => none

example : shape (brackets "[]") = some (⟨0, 2⟩, ⟨1, 1⟩, [], false, 2) := by decide +kernel
example : shape (brackets "[x]" false false) =
    some (⟨0, 3⟩, ⟨1, 2⟩, [⟨1, 2⟩], false, 3) := by decide +kernel
example : shape (brackets "[x,]" false true) =
    some (⟨0, 4⟩, ⟨1, 3⟩, [⟨1, 2⟩], true, 4) := by decide +kernel
example : shape (brackets " [ a, bb , /*c*/ ]") =
    some (⟨1, 18⟩, ⟨2, 10⟩, [⟨3, 4⟩, ⟨6, 8⟩], true, 18) := by decide +kernel

example : (match brackets "[a,b,]" with
    | .hit _ _ trace => trace.tokens.map Token.kind
    | _ => []) = [.leftBracket, .identifier, .comma, .identifier, .comma, .rightBracket] := by
  decide +kernel

example : failure (brackets "x") = some .miss := by decide +kernel
example : failure (brackets "[]" false) = some (.syntaxError 1) := by decide +kernel
example : failure (brackets "[,]") = some (.syntaxError 1) := by decide +kernel
example : failure (brackets "[a,]" true false) = some (.syntaxError 2) := by decide +kernel
example : failure (brackets "[a,,b]") = some (.syntaxError 3) := by decide +kernel
example : failure (brackets "[a,b") = some (.syntaxError 4) := by decide +kernel
example : failure (brackets "[a,\x00]") = some (.lexical ⟨.unexpectedByte, 3⟩) := by decide +kernel

private def angles : Probe (Enclosed (Enclosed Token)) :=
  let left : Probe Token := .tok .typeDelimiter .less
  let right : Probe Token := .tok .typeDelimiter .greater
  .delimited left (.delimited left (tok .identifier) right) right

example : (match probe "<<x>>=" angles with
    | .hit e 5 trace =>
      e.span == ⟨0, 5⟩ && e.value.span == ⟨1, 4⟩ &&
        trace.tokens == [e.left, e.value.left, e.value.value, e.value.right, e.right]
    | _ => false) = true := by decide +kernel

end Spec.TypeScript.Initial.ListExamples
