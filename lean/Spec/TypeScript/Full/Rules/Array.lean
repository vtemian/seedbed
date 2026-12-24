import Spec.TypeScript.Delimited
import Spec.TypeScript.Full.Body

namespace Spec.TypeScript.Full

open Initial (Items tok)

def spreadElement : Body .spread_element Node :=
  .tag ⟨"dots", by decide⟩ (.mapWithContext (fun ctx (t, operand) =>
    Node.inContext ctx ⟨t.span.start, operand.span.stop⟩ .spreadElement (.child operand .nil))
    (.seq (tok .ellipsis) (.cut (.within .freshAssignment (.ref .assignment_expression)))))

def elision {r : Rule} (label : Alternative r) : Body r Node :=
  .tag label (.mapWithContext (fun ctx (p, _) =>
    Node.inContext ctx ⟨p, p⟩ .omittedExpression .nil) (.seq .here (tok .comma)))

def arrayElement : Body .array_element Node :=
  .choice (elision ⟨"elision", by decide⟩)
    (.choice (.tag ⟨"spread", by decide⟩ (.ref .spread_element))
      (.tag ⟨"assignment", by decide⟩ (.within .freshAssignment (.ref .assignment_expression))))

def arraySeparator {r : Rule} : Body r Bool :=
  .choice (.map (fun _ => true) (tok .comma))
    (.map (fun _ => false) (.look (tok .rightBracket)))

def arrayEntry {r : Rule} (item : Body r Node) : Body r (Node × Option Bool) :=
  .suffix (fun _ n => n.kind != .omittedExpression) item (.cut arraySeparator)

def collectArray (start : Nat) (xs : List (Node × Option Bool)) (stop : Nat) : Items Node :=
  let trailing := match xs.getLast? with
    | none => false
    | some (_, flag) => flag.getD true
  ⟨⟨start, stop⟩, xs.map Prod.fst, trailing⟩

def arrayItems {r : Rule} (item : Body r Node) : Body r (Items Node) :=
  .map (fun (start, xs, stop) => collectArray start xs stop)
    (.seq .here (.seq (.many (arrayEntry item)) .here))

def arrayElements : Body .array_elements (Items Node) :=
  .tag ⟨"list", by decide⟩ (arrayItems (.ref .array_element))

def arrayLiteral : Body .array_literal Node :=
  .tag ⟨"brackets", by decide⟩ (.mapWithContext (fun ctx e =>
    Node.inContext ctx e.span .arrayLiteralExpression
      (.many e.value.2 (.flag e.value.1.precedingLineBreak .nil)))
    (.delimited (tok .leftBracket) (.seq (.peek .normal) (.ref .array_elements))
      (tok .rightBracket)))

end Spec.TypeScript.Full
