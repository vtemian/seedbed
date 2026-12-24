import Spec.TypeScript.Full.Rules.LiteralType
import Spec.TypeScript.Full.Rules.TypeArguments
import Spec.TypeScript.Lookahead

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
  typeClose .rightParen (requiredRight .rightParen)

def parenthesizedType : Body .parenthesized_type Node :=
  .tag ⟨"group", by decide⟩ (.mapWithContext (fun ctx e =>
    Node.inContext ctx e.span .parenthesizedType (.child e.value .nil))
    (.delimited (tok .leftParen) (.ref .type) typeParenClose))

def missingTypeName : Body .primary_type Node :=
  let head : Body .primary_type Node := missingTypeAt (.guard (fun _ t =>
    t.kind == .dot || t.kind == .less) (.peek .typeDelimiter))
  let args : Body .primary_type Unit := .map (fun _ => ())
    (.seq (.guard (fun _ t => !t.precedingLineBreak) (.peek .normal)) (.ref .type_arguments))
  let right := Initial.Form.choice (.map (fun _ => ()) (.ref .type_reference)) args
  let dotted := Initial.Form.map (fun _ => ()) (.seq (tok .dot) (Initial.opt right))
  .map Prod.fst (.seq head (.choice dotted args))

def primaryType : Body .primary_type Node :=
  let lead : Body .primary_type Token := .validate (fun _ t =>
    if Initial.NameRole.genericType.accepts t.kind || t.kind == .privateIdentifier || t.kind == .kwNew ||
        dottedKeywords.any (fun x => x.token == t.kind) || t.kind == .eof then none else some t.span.start)
    (.peek .normal)
  let reference : Body .primary_type Node :=
    .choice missingTypeName (.map Prod.snd (.seq lead (.cut (.ref .type_reference))))
  let literal : Body .primary_type Node :=
    .choice (.tag ⟨"literal", by decide⟩ (.ref .literal_type))
      (.tag ⟨"template", by decide⟩ (.ref .template_literal_type))
  let query : Body .primary_type Node :=
    .choice (.tag ⟨"query", by decide⟩ (.ref .type_query))
      (.tag ⟨"import", by decide⟩ (.ref .import_type))
  let jsdoc : Body .primary_type Node :=
    .choice (.tag ⟨"all", by decide⟩ (.ref .jsdoc_all_type))
      (.choice (.tag ⟨"question", by decide⟩ (.ref .jsdoc_question_type))
        (.choice (.tag ⟨"bang", by decide⟩ (.ref .jsdoc_non_nullable_type))
          (.tag ⟨"jsdoc_function", by decide⟩ (.ref .jsdoc_function_type))))
  let compound : Body .primary_type Node :=
    .choice (.tag ⟨"group", by decide⟩ (.ref .parenthesized_type))
      (.choice (.tag ⟨"tuple", by decide⟩ (.ref .tuple_type))
        (.choice (.tag ⟨"mapped", by decide⟩ (.ref .mapped_type))
          (.tag ⟨"object", by decide⟩ (.ref .type_literal))))
  let predicate : Body .primary_type Node :=
    .choice (.tag ⟨"this_predicate", by decide⟩ (.map Prod.snd
        (.seq (nextKind .kwThis) (.ref .type_predicate))))
      (.tag ⟨"asserts", by decide⟩ (.ref .asserts_predicate))
  .choice compound
    (.choice literal
      (.choice (.tag ⟨"keyword", by decide⟩ (.ref .keyword_type))
        (.choice predicate
          (.choice (.tag ⟨"this", by decide⟩ (.ref .this_type))
            (.choice query
              (.choice jsdoc (.tag ⟨"reference", by decide⟩ reference)))))))

structure TypeBracket where
  index : Option Node
  stop : Nat

def TypeBracket.build (ctx : Initial.Context) (head : Node) (b : TypeBracket) : Node :=
  let span : Span := ⟨head.span.start, b.stop⟩
  match b.index with
  | none => Node.inContext ctx span .arrayType (.child head .nil)
  | some i => Node.inContext ctx span .indexedAccessType (.child head (.child i .nil))

def indexTypeStart : Body .postfix_type Unit :=
  typeStart (.peek .normal)

def typeBracketClose : Body .postfix_type Token :=
  typeClose .rightBracket (requiredRight .rightBracket)

def indexedTypeTail : Body .postfix_type TypeBracket :=
  .tag ⟨"indexed", by decide⟩ (.map (fun (_, _, i, t) => ⟨some i, t.span.stop⟩)
    (.seq (postfixToken .leftBracket)
      (.seq indexTypeStart (.seq (.cut (.ref .type)) typeBracketClose))))

def arrayTypeTail : Body .postfix_type TypeBracket :=
  .tag ⟨"array", by decide⟩ (.map (fun (_, t) => ⟨none, t.span.stop⟩)
    (.seq (postfixToken .leftBracket) typeBracketClose))

def typeBracketTail : Body .postfix_type TypeBracket :=
  .choice indexedTypeTail arrayTypeTail

inductive TypeSuffix where
  | bracket (b : TypeBracket)
  | nullable (stop : Nat)
  | nonNullable (stop : Nat)

def TypeSuffix.stop : TypeSuffix → Nat
  | .bracket b => b.stop
  | .nullable p | .nonNullable p => p

def TypeSuffix.build (ctx : Initial.Context) (head : Node) : TypeSuffix → Node
  | .bracket b => b.build ctx head
  | .nullable p => Node.inContext ctx ⟨head.span.start, p⟩ .jSDocNullableType
      (.child head (.flag true .nil))
  | .nonNullable p => Node.inContext ctx ⟨head.span.start, p⟩ .jSDocNonNullableType
      (.child head (.flag true .nil))

def nonNullableTail : Body .postfix_type TypeSuffix :=
  .tag ⟨"non_nullable", by decide⟩
    (.map (fun t => .nonNullable t.span.stop) (postfixToken .bang))

def nullableTail : Body .postfix_type TypeSuffix :=
  .tag ⟨"nullable", by decide⟩ (.map (fun (t, _) => .nullable t.span.stop)
    (.seq (postfixToken .question) (.negative typeAhead)))

def postfixTypeTail : Body .postfix_type TypeSuffix :=
  .choice (.map .bracket typeBracketTail) (.choice nonNullableTail nullableTail)

def postfixType : Body .postfix_type Node :=
  .mapWithContext (fun ctx (head, rest) => rest.foldl (TypeSuffix.build ctx) head)
    (.seq (.tag ⟨"primary", by decide⟩ (.ref .primary_type)) (.many postfixTypeTail))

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

def typeOperandBoundary : TokenKind → Bool
  | .greater | .comma | .rightParen | .rightBracket | .colon | .equal | .arrow => true
  | _ => false

def typeOperandEnd {r} : Body r Token :=
  .guard (fun _ t => typeOperandBoundary t.kind) (.peek .typeDelimiter)

def missingConstituent {r} (s : TypeSeries) : Body r Node :=
  missingTypeAt (.guard (fun _ t =>
    typeOperandBoundary t.kind || t.kind == .bar || t.kind == s.token) (.peek .typeDelimiter))

def typeKeyword {r} (kind : TokenKind) : Body r Token :=
  .validate (fun ctx t =>
    if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then some t.span.start else none)
    (tok kind)

def typePrefix (label : Alternative .type_operator) (op : TokenKind)
    (h : op ∈ [TokenKind.kwKeyof, .kwUnique, .kwReadonly]) : Body .type_operator Node :=
  .tag label (.mapWithContext (fun ctx (t, operand) =>
    Node.inContext ctx ⟨t.span.start, operand.span.stop⟩ .typeOperator
      (.token op h (.child operand .nil)))
    (.seq (typeKeyword op) (.cut (.choice (missingConstituent .intersection) (.ref .type_operator)))))

def typeOperator : Body .type_operator Node :=
  .choice (typePrefix ⟨"keyof", by decide⟩ .kwKeyof (by decide))
    (.choice (typePrefix ⟨"unique", by decide⟩ .kwUnique (by decide))
      (.choice (typePrefix ⟨"readonly", by decide⟩ .kwReadonly (by decide))
        (.choice (.tag ⟨"infer", by decide⟩ (.ref .infer_type))
          (.tag ⟨"postfix", by decide⟩ (.within .conditionalArm (.ref .postfix_type))))))

def ungroupedCallable {r} : Body r Node :=
  .map Prod.snd (.validate (fun ctx (pos, _) => if ctx.flags.typeProbe then none else some pos)
    (.seq .here (.choice (.ref .function_type) (.ref .constructor_type))))

def TypeSeries.next {r} (s : TypeSeries) (member : Body r Node) : Body r (Token × Node) :=
  .seq (tok s.token) (.cut (.choice ungroupedCallable (.choice (missingConstituent s) member)))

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

end Spec.TypeScript.Full
