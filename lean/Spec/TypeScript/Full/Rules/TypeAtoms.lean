import Spec.TypeScript.Full.Rules.Call
import Spec.TypeScript.Full.Rules.LiteralType

namespace Spec.TypeScript.Full

open Initial (tok)

def dottedKeywords : List (Leaf .keyword_type) :=
  [⟨⟨"any", by decide⟩, .kwAny, .anyKeyword, fun _ => .nil⟩,
   ⟨⟨"unknown", by decide⟩, .kwUnknown, .unknownKeyword, fun _ => .nil⟩,
   ⟨⟨"string", by decide⟩, .kwString, .stringKeyword, fun _ => .nil⟩,
   ⟨⟨"number", by decide⟩, .kwNumber, .numberKeyword, fun _ => .nil⟩,
   ⟨⟨"bigint", by decide⟩, .kwBigint, .bigIntKeyword, fun _ => .nil⟩,
   ⟨⟨"symbol", by decide⟩, .kwSymbol, .symbolKeyword, fun _ => .nil⟩,
   ⟨⟨"boolean", by decide⟩, .kwBoolean, .booleanKeyword, fun _ => .nil⟩,
   ⟨⟨"undefined", by decide⟩, .kwUndefined, .undefinedKeyword, fun _ => .nil⟩,
   ⟨⟨"never", by decide⟩, .kwNever, .neverKeyword, fun _ => .nil⟩,
   ⟨⟨"object", by decide⟩, .kwObject, .objectKeyword, fun _ => .nil⟩]

def voidType : Leaf .keyword_type :=
  ⟨⟨"void", by decide⟩, .kwVoid, .voidKeyword, fun _ => .nil⟩

def keywordType : Body .keyword_type Node :=
  dottedKeywords.foldr (fun leaf rest => .choice (typeKeywordLeaf leaf true) rest)
    (typeKeywordLeaf voidType)

def thisType : Body .this_type Node :=
  typeKeywordLeaf ⟨⟨"this", by decide⟩, .kwThis, .thisType, fun _ => .nil⟩

def typeParenClose : Body .parenthesized_type Token :=
  let probe : Body .parenthesized_type Initial.Context := .guard (fun ctx _ => ctx.flags.typeProbe) .context
  let boundary : Body .parenthesized_type Token := .guard
    (fun _ t => t.kind == .greater || t.kind == .comma) (.peek .typeDelimiter)
  let missing := Initial.Form.map (fun (_, p, _) => Token.mk .rightParen ⟨p, p⟩ [] .normal .plain)
    (.seq probe (.seq .here boundary))
  .choice missing (requiredRight .rightParen)

def parenthesizedType : Body .parenthesized_type Node :=
  .tag ⟨"group", by decide⟩ (.mapWithContext (fun ctx e =>
    Node.inContext ctx e.span .parenthesizedType (.child e.value .nil))
    (.delimited (tok .leftParen) (.ref .type) typeParenClose))

def primaryType : Body .primary_type Node :=
  let lead : Body .primary_type Token := .validate (fun _ t =>
    if Initial.NameRole.genericType.accepts t.kind || t.kind == .privateIdentifier ||
        dottedKeywords.any (fun x => x.token == t.kind) || t.kind == .eof then none else some t.span.start)
    (.peek .normal)
  .choice (.tag ⟨"group", by decide⟩ (.ref .parenthesized_type))
    (.choice (.tag ⟨"literal", by decide⟩ (.ref .literal_type))
      (.choice (.tag ⟨"keyword", by decide⟩ (.ref .keyword_type))
        (.choice (.tag ⟨"this", by decide⟩ (.ref .this_type))
          (.tag ⟨"reference", by decide⟩ (.map Prod.snd (.seq lead (.cut (.ref .type_reference))))))))

def postfixType : Body .postfix_type Node :=
  .tag ⟨"primary", by decide⟩ (.ref .primary_type)

def typeOperator : Body .type_operator Node :=
  .tag ⟨"postfix", by decide⟩ (.within .conditionalArm (.ref .postfix_type))

def intersectionType : Body .intersection_type Node :=
  .tag ⟨"first", by decide⟩ (.ref .type_operator)

def unionType : Body .union_type Node :=
  .tag ⟨"first", by decide⟩ (.ref .intersection_type)

def conditionalType : Body .conditional_type Node :=
  .tag ⟨"union", by decide⟩ (.ref .union_type)

def typeRule : Body .type Node :=
  .within .type (.tag ⟨"conditional", by decide⟩ (.ref .conditional_type))

end Spec.TypeScript.Full
