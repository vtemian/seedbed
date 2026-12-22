import Spec.TypeScript.Full.Rules.ArrowHead
import Spec.TypeScript.Full.Rules.CallableType
import Spec.TypeScript.Full.Rules.Unary

namespace Spec.TypeScript.Full

open Initial (Items opt tok)

structure ArrowHead where
  start : Nat
  modifiers : Option (Items Node)
  types : Option Delimited
  parameters : Items Node
  result : Option Node
  marker : Token

def ArrowHead.build (ctx : Initial.Context) (head : ArrowHead) (body : Node) : Node :=
  let marker := Node.inContext ctx head.marker.span .equalsGreaterThanToken .nil
  Node.inContext ctx ⟨head.start, body.span.stop⟩ .arrowFunction
    (.optionalMany head.modifiers (.optionalMany (head.types.map Delimited.items)
      (.many head.parameters (.optional head.result (.child marker (.child body (.derived .nil)))))))

def arrowSingleton (pos : Nat) (n : Node) : Items Node :=
  ⟨⟨pos, n.span.stop⟩, [n], false⟩

def arrowModifiers (isAsync : Bool) : Body .arrow_function (Option (Items Node)) :=
  if isAsync then .map (fun (p, n) => some (arrowSingleton p n))
    (.seq .here (.ref .async_arrow_head))
  else .map (fun _ => none) .here

def simpleArrowHead (isAsync : Bool) : Body .arrow_function ArrowHead :=
  let marker : Body .arrow_function Token := if isAsync then postfixToken .arrow else tok .arrow
  .map (fun (first, mods, pos, name, t) =>
    ⟨first.span.start, mods, none, arrowSingleton pos name, none, t⟩)
    (.seq (.peek .normal) (.seq (arrowModifiers isAsync)
      (.seq .here (.seq (.ref .single_parameter) marker))))

def arrowBody (isAsync : Bool) : Body .arrow_function Node :=
  .within (.conciseArrow isAsync) (.choice (.ref .concise_body) missingExpression)

def simpleArrow (label : Alternative .arrow_function) (isAsync : Bool) : Body .arrow_function Node :=
  .tag label (.mapWithContext (fun ctx (head, body) => ArrowHead.build ctx head body)
    (.seq (.attempt (simpleArrowHead isAsync)) (arrowBody isAsync)))

def arrowDecision (isAsync generic : Bool) : Body .arrow_function ArrowDecision :=
  let probe : Body .arrow_function ArrowDecision :=
    if generic then genericArrowDecision else parenArrowDecision
  if isAsync then
    .observe (.map (fun (_, _, decision) => decision)
      (.seq (tok .kwAsync) (.seq (.guard (fun _ t => !t.precedingLineBreak) (.peek .normal)) probe)))
  else probe

def delimitedArrowHead (isAsync generic : Bool) : Body .arrow_function ArrowHead :=
  let kind : Initial.FunctionKind := if isAsync then .asyncFunction else .ordinary
  let types : Body .arrow_function (Option Delimited) :=
    if generic then .map some (.ref .generic_arrow_head) else .map (fun _ => none) .here
  let params : Body .arrow_function Delimited :=
    .map Prod.snd (.seq (signatureDelimiter .leftParen) (.within (.parameters kind) (.ref .parenthesized_head)))
  .map (fun (first, mods, ts, ps, result, marker) =>
    ⟨first.span.start, mods, ts, ps.items, result, marker⟩)
    (.seq (.peek .normal) (.seq (arrowModifiers isAsync) (.seq types (.seq params
      (.seq (opt (.ref .return_annotation)) (requiredRight .arrow))))))

def arrowNeedsColon (ctx : Initial.Context) (pair : ArrowHead × Node) : Bool :=
  !ctx.flags.allowArrowReturn && pair.1.result.isSome

def possibleArrow (head : Body .arrow_function ArrowHead) (body : Body .arrow_function Node) :
    Body .arrow_function Node :=
  .mapWithContext (fun ctx ((h, n), _) => ArrowHead.build ctx h n)
    (.guard (fun ctx (pair, colon) => !arrowNeedsColon ctx pair || colon.isSome)
      (.suffix arrowNeedsColon (.seq (.attempt head) body) (.look (tok .colon))))

def delimitedArrow (label : Alternative .arrow_function) (isAsync generic : Bool) :
    Body .arrow_function Node :=
  let probe := arrowDecision isAsync generic
  let head := delimitedArrowHead isAsync generic
  let body := arrowBody isAsync
  let definite : Body .arrow_function Node := .mapWithContext (fun ctx (_, h, n) =>
    ArrowHead.build ctx h n) (.seq (.guard (fun _ d => d == .definite) probe)
      (.cut (.seq head (.within .freshAssignment body))))
  let possible : Body .arrow_function Node := .map Prod.snd
    (.seq (.guard (fun _ d => d == .possible) probe) (possibleArrow head body))
  .tag label (.choice definite possible)

def arrowFunction : Body .arrow_function Node :=
  .choice (simpleArrow ⟨"simple", by decide⟩ false)
    (.choice (simpleArrow ⟨"async_simple", by decide⟩ true)
      (.choice (delimitedArrow ⟨"parenthesized", by decide⟩ false false)
        (.choice (delimitedArrow ⟨"generic", by decide⟩ false true)
          (.choice (delimitedArrow ⟨"async_parenthesized", by decide⟩ true false)
            (delimitedArrow ⟨"async_generic", by decide⟩ true true)))))

def arrowBlock : Body .concise_body Node :=
  .choice (.map Prod.snd (.seq (.guard (fun ctx _ => ctx.flags.awaitContext) .context)
    (.within (.functionBody .asyncFunction) (.ref .block))))
    (.within (.functionBody .ordinary) (.ref .block))

def conciseBody : Body .concise_body Node :=
  .choice (.tag ⟨"block", by decide⟩ (.map Prod.snd (.seq (nextKind .leftBrace) (.cut arrowBlock))))
    (.tag ⟨"expression", by decide⟩ (.ref .assignment_expression))

end Spec.TypeScript.Full
