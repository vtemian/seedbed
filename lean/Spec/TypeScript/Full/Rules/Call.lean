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

inductive Access where
  | call (args : Initial.Items Node)
  | tagged (template : Node)

structure Suffix where
  access : Access
  stop : Nat

def Suffix.apply (ctx : Initial.Context) (head : Node) (s : Suffix) : Node :=
  let span := ⟨head.span.start, s.stop⟩
  match s.access with
  | .call args => .inContext ctx span .callExpression
      (.child head (.optional none (.optionalMany none (.many args .nil))))
  | .tagged tpl => .inContext ctx span .taggedTemplateExpression
      (.child head (.optional none (.optionalMany none (.child tpl .nil))))

def takenSuffix {r} (action : Body r Access) : Body r Suffix :=
  .map (fun (item, stop) => ⟨item, stop⟩) (.seq action .here)

def leftHead : Body .left_hand_side Node :=
  .choice (.tag ⟨"super", by decide⟩ (.ref .super_expression))
    (.tag ⟨"primary", by decide⟩ (.ref .primary_expression))

def callSuffix : Body .left_hand_side Delimited :=
  .tag ⟨"call", by decide⟩ (.ref .arguments)

def taggedSuffix {r} (label : Alternative r) : Body r Access :=
  .tag label (.map Access.tagged (.ref .tagged_template))

def accessSuffix : Body .left_hand_side Suffix :=
  takenSuffix (.choice (.map (fun args => .call args.items) callSuffix)
    (taggedSuffix ⟨"tagged", by decide⟩))

def leftHandSide : Body .left_hand_side Node :=
  .mapWithContext (fun ctx (head, xs) => xs.foldl (Suffix.apply ctx) head)
    (.seq leftHead (.many accessSuffix))

end Spec.TypeScript.Full
