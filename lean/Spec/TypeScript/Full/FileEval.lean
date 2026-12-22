import Spec.TypeScript.Full.ExpressionEval

namespace Spec.TypeScript.Full

open Initial

theorem sourceElements_hit {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
    {items : Items Node} {tr : Derivation}
    (hit : eval src call ctx pos sourceElements = .hit items stop tr) :
    ∃ inner, call .statement_list ctx pos = .hit items stop inner ∧
      tr = { inner with marks := ⟨.file, "elements", pos, stop⟩ :: inner.marks } := by
  obtain ⟨_, inner, hs, rfl⟩ := eval_tag_hit.mp hit
  exact ⟨inner, hs, rfl⟩

private def fileShape (text : String) : Option (List Kind × Span × List Rule) :=
  let src := ascii text
  match runFile grammar src (.root .tsx) 100 with
  | .fail _ => none
  | .hit (items, eof) _ tr =>
    some (items.values.map Node.kind, eof.span, (tr.marks.take 2).map Mark.rule)

example : fileShape "/*x*/" = some ([], ⟨5, 5⟩, [.file, .statement_list]) := by decide +kernel

example : fileShape "let x=1; <A/>;\n" =
    some ([.variableStatement, .expressionStatement], ⟨15, 15⟩, [.file, .statement_list]) :=
  by decide +kernel

example : fileShape "x;}" = none := by decide +kernel

end Spec.TypeScript.Full
