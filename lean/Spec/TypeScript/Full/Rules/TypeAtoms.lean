import Spec.TypeScript.Full.Rules.LiteralType
import Spec.TypeScript.Full.Rules.TypeArguments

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

def typeClose {r} (kind outer : TokenKind) : Body r Token :=
  let probe : Body r Initial.Context := .guard (fun ctx _ => ctx.flags.typeProbe) .context
  let boundary : Body r Token := .guard
    (fun _ t => t.kind == .greater || t.kind == .comma || t.kind == outer) (.peek .typeDelimiter)
  let missing := Initial.Form.map (fun (_, p, _) => Token.mk kind ⟨p, p⟩ [] .normal .plain)
    (.seq probe (.seq .here boundary))
  .choice missing (requiredRight kind)

def typeParenClose : Body .parenthesized_type Token :=
  typeClose .rightParen .rightBracket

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

structure TypeBracket where
  index : Option Node
  stop : Nat

def TypeBracket.build (ctx : Initial.Context) (head : Node) (b : TypeBracket) : Node :=
  let span : Span := ⟨head.span.start, b.stop⟩
  match b.index with
  | none => Node.inContext ctx span .arrayType (.child head .nil)
  | some i => Node.inContext ctx span .indexedAccessType (.child head (.child i .nil))

def parenthesizedTypeLead (ctx : Initial.Context) : TokenKind → Bool
  | .rightParen | .privateIdentifier | .at | .kwConst | .kwDefault | .kwExport | .kwIn => true
  | k => typeArgumentLead ctx k

def indexTypeStart : Body .postfix_type Unit :=
  let signed : Body .postfix_type Unit := .look (.seq (tok .minus) .numberAhead)
  let inner : Body .postfix_type Unit := .choice
    (.map (fun _ => ()) (.guard (fun ctx t => parenthesizedTypeLead ctx t.kind) (.peek .normal))) signed
  let group : Body .postfix_type Unit :=
    .look (.seq (tok .leftParen) (.seq (.many (tok .leftParen)) inner))
  .choice group (.choice (.map (fun _ => ()) (.guard (fun ctx t =>
    t.kind != .leftParen && typeArgumentLead ctx t.kind) (.peek .normal))) signed)

def typeBracketClose : Body .postfix_type Token :=
  typeClose .rightBracket .rightParen

def indexedTypeTail : Body .postfix_type TypeBracket :=
  .tag ⟨"indexed", by decide⟩ (.map (fun (_, _, i, t) => ⟨some i, t.span.stop⟩)
    (.seq (postfixToken .leftBracket)
      (.seq indexTypeStart (.seq (.cut (.ref .type)) typeBracketClose))))

def arrayTypeTail : Body .postfix_type TypeBracket :=
  .tag ⟨"array", by decide⟩ (.map (fun (_, t) => ⟨none, t.span.stop⟩)
    (.seq (postfixToken .leftBracket) typeBracketClose))

def postfixTypeTail : Body .postfix_type TypeBracket :=
  .choice indexedTypeTail arrayTypeTail

def postfixType : Body .postfix_type Node :=
  .mapWithContext (fun ctx (head, rest) => rest.foldl (TypeBracket.build ctx) head)
    (.seq (.tag ⟨"primary", by decide⟩ (.ref .primary_type)) (.many postfixTypeTail))

def typeOperator : Body .type_operator Node :=
  .tag ⟨"postfix", by decide⟩ (.within .conditionalArm (.ref .postfix_type))

inductive TypeSeries where
  | union | intersection

def TypeSeries.token : TypeSeries → TokenKind
  | .union => .bar
  | .intersection => .ampersand

def TypeSeries.build (s : TypeSeries) (ctx : Initial.Context) (pos : Nat)
    (lead : Option Token) (head : Node) (rest : List Node) (stop : Nat) : Node :=
  if lead.isNone && rest.isEmpty then head
  else
    let span : Span := ⟨(lead.map (·.span.start)).getD head.span.start, stop⟩
    let types : Initial.Items Node := ⟨⟨pos, stop⟩, head :: rest, false⟩
    match s with
    | .union => Node.inContext ctx span .unionType (.many types .nil)
    | .intersection => Node.inContext ctx span .intersectionType (.many types .nil)

def missingConstituent {r} (s : TypeSeries) : Body r Node :=
  missingTypeAt (.guard (fun _ t =>
    t.kind == .greater || t.kind == .comma || t.kind == .rightParen || t.kind == .rightBracket ||
      t.kind == .bar || t.kind == s.token) (.peek .typeDelimiter))

def TypeSeries.next {r} (s : TypeSeries) (member : Body r Node) : Body r (Token × Node) :=
  .seq (tok s.token) (.cut (.choice (missingConstituent s) member))

def TypeSeries.start {r} (s : TypeSeries) (first leading : Alternative r)
    (member : Body r Node) : Body r (Option Token × Node) :=
  .choice (.tag leading (.map (fun (t, n) => (some t, n)) (s.next member)))
    (.tag first (.map (fun n => (none, n)) member))

def TypeSeries.tail {r} (s : TypeSeries) (more : Alternative r) (member : Body r Node) : Body r Node :=
  .tag more (.map Prod.snd (s.next member))

def typeSeries {r} (s : TypeSeries) (first leading more : Alternative r)
    (member : Body r Node) : Body r Node :=
  .mapWithContext (fun ctx (pos, (lead, head), rest, stop) => s.build ctx pos lead head rest stop)
    (.seq .here (.seq (s.start first leading member) (.seq (.many (s.tail more member)) .here)))

def intersectionType : Body .intersection_type Node :=
  typeSeries .intersection ⟨"first", by decide⟩ ⟨"leading", by decide⟩
    ⟨"more", by decide⟩ (.ref .type_operator)

def unionType : Body .union_type Node :=
  typeSeries .union ⟨"first", by decide⟩ ⟨"leading", by decide⟩
    ⟨"more", by decide⟩ (.ref .intersection_type)

def conditionalType : Body .conditional_type Node :=
  .tag ⟨"union", by decide⟩ (.ref .union_type)

def typeRule : Body .type Node :=
  .within .type (.tag ⟨"conditional", by decide⟩ (.ref .conditional_type))

end Spec.TypeScript.Full
