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

def propertyPart (label : Alternative .property_access) (part : Body .property_access Node) :
    Body .property_access Node :=
  .tag label (.map (fun ((_, name), _) => name)
    (.guard (fun _ (_, next) => !next.any (fun t => !t.precedingLineBreak && propertyWord t))
      (.suffix (fun _ (t, _) => t.precedingLineBreak)
        (.seq (.peek .normal) part) (.peek .normal))))

def propertyAccess : Body .property_access Node :=
  .choice (propertyPart ⟨"private", by decide⟩ (.ref .private_name))
    (propertyPart ⟨"name", by decide⟩ (.ref .property_identifier))

def requiredRight {r : Rule} (kind : TokenKind) : Body r Token :=
  .map Prod.snd (.seq (.validate (fun _ t => if t.kind == kind then none else some t.span.start)
    (.peek .normal)) (tok kind))

def elementAccess : Body .element_access Node :=
  .tag ⟨"brackets", by decide⟩ (.map (fun e => e.value)
    (.delimited (tok .leftBracket) (.within .allowIn (.ref .expression)) (requiredRight .rightBracket)))

inductive Access where
  | call (args : Initial.Items Node)
  | tagged (template : Node)
  | property (name : Node)
  | element (index : Node)
  | nonNull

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
  | .property name => .inContext ctx span .propertyAccessExpression
      (.child head (.optional none (.child name .nil)))
  | .element index => .inContext ctx span .elementAccessExpression
      (.child head (.optional none (.child index .nil)))
  | .nonNull => .inContext ctx span .nonNullExpression (.child head .nil)

def takenSuffix {r} (action : Body r Access) : Body r Suffix :=
  .map (fun (item, stop) => ⟨item, stop⟩) (.seq action .here)

def leftHead : Body .left_hand_side Node :=
  .choice (.tag ⟨"super", by decide⟩ (.ref .super_expression))
    (.choice (.tag ⟨"import", by decide⟩ (.ref .import_head))
      (.choice (metaStart ⟨"import_meta", by decide⟩ .kwImport)
        (.tag ⟨"primary", by decide⟩ (.ref .primary_expression))))

def callSuffix : Body .left_hand_side Delimited :=
  .tag ⟨"call", by decide⟩ (.ref .arguments)

def taggedSuffix {r} (label : Alternative r) : Body r Access :=
  .tag label (.map Access.tagged (.ref .tagged_template))

def propertySuffix {r} (label : Alternative r) : Body r Access :=
  .tag label (.map (fun (_, name) => .property name)
    (.seq (tok .dot) (requiredProperty (.ref .property_access))))

def elementSuffix {r} (label : Alternative r) : Body r Access :=
  .tag label (.map (fun (_, index) => .element index)
    (.seq (.guard (fun ctx _ => !ctx.flags.decorator) .context) (.ref .element_access)))

def postfixToken {r : Rule} (kind : TokenKind) : Body r Token :=
  .guard (fun _ t => !t.precedingLineBreak) (tok kind)

def nonNullSuffix {r} (label : Alternative r) : Body r Access :=
  .tag label (.map (fun _ => .nonNull) (postfixToken .bang))

def memberSuffix {r} (property element tagged nonNull : Alternative r) : Body r Access :=
  .choice (propertySuffix property) (.choice (elementSuffix element)
    (.choice (taggedSuffix tagged) (nonNullSuffix nonNull)))

def accessSuffix : Body .left_hand_side Suffix :=
  takenSuffix (.choice (.map (fun args => .call args.items) callSuffix)
    (memberSuffix ⟨"property", by decide⟩ ⟨"element", by decide⟩
      ⟨"tagged", by decide⟩ ⟨"non_null", by decide⟩))

def leftHandSide : Body .left_hand_side Node :=
  .mapWithContext (fun ctx (head, xs) => xs.foldl (Suffix.apply ctx) head)
    (.seq leftHead (.many accessSuffix))

end Spec.TypeScript.Full
