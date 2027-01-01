import Spec.TypeScript.JavaScript.AngleExamples
import Spec.TypeScript.JavaScript.FlowExamples

namespace Spec.TypeScript.JavaScript.OptionalExamples

open FlowExamples (outcome accepted)
open Angle (expression)

theorem private_chain (goal : SourceType) (mode : Mode) :
    (match expression (.javascript goal) mode "o?.#x.#y" with
    | .hit n 8 tr => n.preorder.map Full.Node.kind ==
        [.propertyAccessExpression, .propertyAccessExpression, .identifier,
          .questionDotToken, .privateIdentifier, .privateIdentifier] &&
      (n.preorder.filter (·.flags.optionalChain)).map (·.span.stop) == [8, 5] &&
      tr.tokens.map (fun t => (t.kind, t.span)) ==
        [(.identifier, ⟨0, 1⟩), (.questionDot, ⟨1, 3⟩), (.privateIdentifier, ⟨3, 5⟩),
         (.dot, ⟨5, 6⟩), (.privateIdentifier, ⟨6, 8⟩)] &&
      tr.marks.contains ⟨.optional_suffix, "property", 3, 5⟩ &&
      tr.marks.contains ⟨.optional_chain, "property", 5, 8⟩
    | _ => false) = true := by cases goal <;> cases mode <;> decide +kernel

private def fails (lang : Language) (mode : Mode) (text : String) (pos : Nat) : Bool :=
  match expression lang mode text with
  | .fail (.syntaxError offset) => offset == pos
  | _ => false

example (mode : Mode) : fails .typescript mode "obj?. /*x*/ #x" 5 = true := by
  cases mode <;> decide +kernel
example (mode : Mode) : fails .typescript mode "obj?.a. /*x*/ #x" 7 = true := by
  cases mode <;> decide +kernel
example : fails (.javascript .script) .ts "obj?.  +" 7 = true := by decide +kernel
example : fails (.javascript .module) .tsx "obj?.a.  +" 9 = true := by decide +kernel

example : accepted "class C{#x;m(o){return o?.#x()}}" .mjs = true := by decide +kernel
example : accepted "class C{#x;m(o){return o?.a. /*x*/ #x}}" .cjs = true := by decide +kernel
example : accepted "class C{#x;m(o){return <A>{o?.#x}</A>}}" .jsx = true := by decide +kernel
example : accepted "class C{#x;m(){delete this?.#x.a}}" = true := by decide +kernel
example : outcome "class C{#x;m(){delete this?.#x}}" =
    .violation .operator_check "delete_private" ⟨22, 30⟩ 35 := by decide +kernel
example : outcome "class C{#x;m(){delete (this?.a.#x)}}" .jsx =
    .violation .operator_check "delete_private" ⟨23, 33⟩ 35 := by decide +kernel

end Spec.TypeScript.JavaScript.OptionalExamples
