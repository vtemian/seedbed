import Spec.TypeScript.Full.Rules.Array
import Spec.TypeScript.Full.Rules.Object
import Spec.TypeScript.Full.Rules.Unary

namespace Spec.TypeScript.Full

open Initial (opt tok)

def Node.binding (ctx : Initial.Context) (dots key : Option Node) (name : Node) (init : Option Node) :
    Node :=
  let first := dots.getD (key.getD name)
  let last := init.getD name
  Node.inContext ctx ⟨first.span.start, last.span.stop⟩ .bindingElement
    (.optional dots (.optional key (.child name (.optional init .nil))))

def restBinding : Body .rest_binding Node :=
  .tag ⟨"dots", by decide⟩ (tokenNode .ellipsis .dotDotDotToken .nil)

def missingInitializer : Body .initializer Node :=
  let probe : Body .initializer Initial.Context := .guard (fun ctx _ => ctx.flags.typeProbe) .context
  let boundary : Body .initializer Token := .guard (fun _ t => t.kind == .comma ||
    t.kind == .rightParen || t.kind == .rightBracket || t.kind == .rightBrace) (.peek .normal)
  .map (fun (ctx, pos, _) => Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil))
    (.seq probe (.seq .here boundary))

def initializerTarget : Body .initializer Node :=
  .choice missingInitializer (.choice (.ref .assignment_expression) missingExpression)

def initializer : Body .initializer Node :=
  .tag ⟨"equal", by decide⟩ (.map Prod.snd
    (.seq (tok .equal) (.cut (.within .freshAssignment initializerTarget))))

def bindingName : Body .binding_name Node :=
  .choice (.tag ⟨"identifier", by decide⟩ (.ref .binding_identifier))
    (.choice (.tag ⟨"array", by decide⟩ (.ref .array_binding_pattern))
      (.tag ⟨"object", by decide⟩ (.ref .object_binding_pattern)))

private def withRest {r : Rule} (name : Body r Node) : Body r (Option Node × Node) :=
  .choice (.map (fun (t, n) => (some t, n)) (.seq (.ref .rest_binding) (.cut name)))
    (.map (fun n => (none, n)) name)

def bindingElement : Body .binding_element Node :=
  .choice (elision ⟨"elision", by decide⟩)
    (.tag ⟨"item", by decide⟩ (.mapWithContext (fun ctx ((dots, name), init) =>
      Node.binding ctx dots none name init)
      (.seq (withRest (.ref .binding_name)) (opt (.ref .initializer)))))

def bindingProperty : Body .binding_property Node :=
  .choice (.tag ⟨"shorthand", by decide⟩ (.mapWithContext (fun ctx (dots, name, _, init) =>
      Node.binding ctx dots none name init)
      (.seq (opt (.ref .rest_binding)) (.seq (.ref .binding_identifier)
        (.seq (.negative (tok .colon)) (opt (.ref .initializer)))))))
    (.tag ⟨"renamed", by decide⟩ (.mapWithContext (fun ctx ((dots, key), _, name, init) =>
      Node.binding ctx dots (some key) name init)
      (.seq (withRest (.ref .property_name)) (.seq (.cut (tok .colon))
        (.seq (.cut (.ref .binding_name)) (opt (.ref .initializer)))))))

def arrayBindingPattern : Body .array_binding_pattern Node :=
  .tag ⟨"brackets", by decide⟩ (.mapWithContext (fun ctx e =>
    Node.inContext ctx e.span .arrayBindingPattern (.many e.value .nil))
    (.delimited (tok .leftBracket) (.within .allowIn (arrayItems (.ref .binding_element)))
      (tok .rightBracket)))

def objectBindingPattern : Body .object_binding_pattern Node :=
  .tag ⟨"braces", by decide⟩ (.mapWithContext (fun ctx e =>
    Node.inContext ctx e.span .objectBindingPattern (.many e.value .nil))
    (.delimited (tok .leftBrace) (.within .allowIn (.commaItems (.ref .binding_property) true true))
      (tok .rightBrace)))

end Spec.TypeScript.Full
