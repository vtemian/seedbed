import Spec.TypeScript.Delimited
import Spec.TypeScript.Full.Body
import Spec.TypeScript.Full.Rules.Modifier
import Spec.TypeScript.Lookahead
import Spec.TypeScript.Separated

namespace Spec.TypeScript.Full

open Initial (Items opt tok)

def computedName : Body .computed_name Node :=
  .tag ⟨"brackets", by decide⟩ (.mapWithContext (fun ctx e =>
    Node.inContext ctx e.span .computedPropertyName (.child e.value .nil))
    (.delimited (tok .leftBracket) (.within .allowIn (.ref .expression)) (tok .rightBracket)))

def spreadAssignment : Body .property Node :=
  .tag ⟨"spread", by decide⟩ (.mapWithContext (fun ctx (t, value) =>
    Node.inContext ctx ⟨t.span.start, value.span.stop⟩ .spreadAssignment (.child value .nil))
    (.seq (tok .ellipsis) (.cut (.within .freshAssignment (.ref .assignment_expression)))))

def tokenNode {r : Rule} (token : TokenKind) (kind : Kind) (fields : Fields Node kind.layout) :
    Body r Node :=
  .mapWithContext (fun ctx t => Node.inContext ctx t.span kind fields) (tok token)

private def key (name : Body .property Node) :
    Body .property (Token × Option (Items Node) × Node × Option Node × Option Node) :=
  .seq (.peek .normal) (.seq (opt modifierGroups) (.seq name
    (.seq (opt (tokenNode .question .questionToken .nil)) (opt (tokenNode .bang .exclamationToken .nil)))))

private def propertyValue : Body .property Node :=
  .cut (.within .allowIn (.within .freshAssignment (.ref .assignment_expression)))

def propertyAssignment : Body .property Node :=
  .tag ⟨"assignment", by decide⟩ (.mapWithContext (fun ctx ((first, mods, name, q, b), _, value) =>
    Node.inContext ctx ⟨first.span.start, value.span.stop⟩ .propertyAssignment
      (.optionalMany mods (.child name (.optional q (.optional b (.child value .nil))))))
    (.seq (key (.ref .property_name)) (.seq (.cut (tok .colon)) propertyValue)))

private def shorthand (label : Alternative .property) (tail : Body .property (Option (Node × Node))) :
    Body .property Node :=
  .tag label (.mapWithContext (fun ctx ((first, mods, name, q, b), init, stop) =>
    Node.inContext ctx ⟨first.span.start, stop⟩ .shorthandPropertyAssignment
      (.optionalMany mods (.child name (.optional q (.optional b
        (.optional (init.map Prod.fst) (.optional (init.map Prod.snd) .nil)))))))
    (.seq (key (.ref .identifier_reference)) (.seq tail .here)))

def objectMember : Body .property Node :=
  .choice (.tag ⟨"getter", by decide⟩ (.ref .get_accessor))
    (.choice (.tag ⟨"setter", by decide⟩ (.ref .set_accessor))
      (.tag ⟨"method", by decide⟩ (.ref .method_declaration)))

def property : Body .property Node :=
  let defaultValue := .seq (tokenNode .equal .equalsToken .nil) propertyValue
  .choice (.choice spreadAssignment (.within .objectMember objectMember))
    (.choice (shorthand ⟨"default", by decide⟩ (.map some defaultValue))
      (.choice (shorthand ⟨"shorthand", by decide⟩ (.map (fun _ => none) (.negative (tok .colon))))
        propertyAssignment))

def propertyStep : Body .property_list Node :=
  let start : Body .property_list Token := .validate (fun _ t =>
    if t.kind == .at then some t.span.start else none) (.peek .normal)
  .map Prod.snd (.seq start (.ref .property))

def propertyList : Body .property_list (Items Node) :=
  .tag ⟨"list", by decide⟩ (.commaItems propertyStep true true)

def objectLiteral : Body .object_literal Node :=
  .tag ⟨"braces", by decide⟩ (.mapWithContext (fun ctx e =>
    Node.inContext ctx e.span .objectLiteralExpression
      (.many e.value.2 (.flag e.value.1.precedingLineBreak .nil)))
    (.delimited (tok .leftBrace) (.seq (.peek .normal) (.ref .property_list))
      (tok .rightBrace)))

end Spec.TypeScript.Full
