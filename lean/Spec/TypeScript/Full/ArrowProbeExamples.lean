import Spec.TypeScript.Eval
import Spec.TypeScript.Full.Rules.ArrowProbe

namespace Spec.TypeScript.Full.ArrowProbeExamples

open Initial (Reply ascii eval)

def probe (head : Body .arrow_function ArrowDecision) (mode : Mode) (text : String) :
    Reply ArrowDecision :=
  eval (ascii text) (fun _ _ _ => .fail .miss) (.root mode) 0 head

private def paren := probe parenArrowDecision .ts

example : paren "x => x" = .fail .miss := by decide +kernel
example : paren "() => 0" = .hit .definite 0 {} := by decide +kernel
example : paren "()" = .hit .declined 0 {} := by decide +kernel
example : paren "(x)" = .hit .possible 0 {} := by decide +kernel
example : paren "(x, y)" = .hit .possible 0 {} := by decide +kernel
example : paren "(x = 1)" = .hit .possible 0 {} := by decide +kernel
example : paren "(x: T)" = .hit .definite 0 {} := by decide +kernel
example : paren "(x?: T): U => x!" = .hit .definite 0 {} := by decide +kernel
example : paren "(x?)" = .hit .definite 0 {} := by decide +kernel
example : paren "(x? y : z)" = .hit .declined 0 {} := by decide +kernel
example : paren "(...xs)" = .hit .definite 0 {} := by decide +kernel
example : paren "({x})" = .hit .possible 0 {} := by decide +kernel
example : paren "([x])" = .hit .possible 0 {} := by decide +kernel
example : paren "(async)" = .hit .possible 0 {} := by decide +kernel
example : paren "(async x => x)" = .hit .declined 0 {} := by decide +kernel
example : paren "(public x)" = .hit .definite 0 {} := by decide +kernel
example : paren "(public as T)" = .hit .declined 0 {} := by decide +kernel

theorem bareGeneric_decisions :
    probe genericArrowDecision .ts "<T>(x)=>x" = .hit .possible 0 {} ∧
    probe genericArrowDecision .tsx "<T>(x)=>x" = .hit .declined 0 {} := by decide +kernel

private def jsx := probe genericArrowDecision .tsx

example : jsx "(x)" = .fail .miss := by decide +kernel
example : jsx "<T,>" = .hit .definite 0 {} := by decide +kernel
example : jsx "<const T,>" = .hit .definite 0 {} := by decide +kernel
example : jsx "<const T>" = .hit .declined 0 {} := by decide +kernel
example : jsx "<T = U>" = .hit .definite 0 {} := by decide +kernel
example : jsx "<T extends {}>" = .hit .definite 0 {} := by decide +kernel
example : jsx "<T extends={x}>" = .hit .declined 0 {} := by decide +kernel
example : jsx "<T extends>" = .hit .declined 0 {} := by decide +kernel
example : jsx "<T extends/>" = .hit .declined 0 {} := by decide +kernel

end Spec.TypeScript.Full.ArrowProbeExamples
