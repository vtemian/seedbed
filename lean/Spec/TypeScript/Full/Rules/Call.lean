import Spec.TypeScript.Delimited
import Spec.TypeScript.Full.Rules.Atoms
import Spec.TypeScript.Separated

namespace Spec.TypeScript.Full

open Initial (tok)

def argument : Body .argument Node :=
  .within .allowIn (.within .expression
    (.choice (.tag ⟨"spread", by decide⟩ (.ref .spread_element))
      (.tag ⟨"assignment", by decide⟩ (.ref .assignment_expression))))

def arguments : Body .arguments Delimited :=
  .tag ⟨"parentheses", by decide⟩ (.map (fun e => ⟨e.span, e.value⟩)
    (.delimited (tok .leftParen) (.commaItems (.ref .argument) true true) (tok .rightParen)))

def Node.call (ctx : Initial.Context) (head : Node) (args : Delimited) : Node :=
  Node.inContext ctx ⟨head.span.start, args.span.stop⟩ .callExpression
    (.child head (.optional none (.optionalMany none (.many args.items .nil))))

def leftHead : Body .left_hand_side Node :=
  .choice (.tag ⟨"super", by decide⟩ (.ref .super_expression))
    (.tag ⟨"primary", by decide⟩ (.ref .primary_expression))

def callSuffix : Body .left_hand_side Delimited :=
  .tag ⟨"call", by decide⟩ (.ref .arguments)

def leftHandSide : Body .left_hand_side Node :=
  .mapWithContext (fun ctx (head, args) => args.foldl (Node.call ctx) head)
    (.seq leftHead (.many callSuffix))

end Spec.TypeScript.Full
