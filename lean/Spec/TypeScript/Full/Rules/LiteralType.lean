import Spec.TypeScript.Full.Rules.Template

namespace Spec.TypeScript.Full

open Initial (tok)

def typeKeywordLeaf {r} (leaf : Leaf r) (noDot : Bool := false) : Body r Node :=
  let token : Body r Token := if noDot then
      .map Prod.fst (.seq (tok leaf.token) (.guard (fun _ t => t.kind != .dot) (.peek .normal)))
    else tok leaf.token
  .tag leaf.label (.mapWithContext (fun ctx t => Node.inContext ctx t.span leaf.kind (leaf.fields t))
    (.validate (fun ctx t =>
      if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then some t.span.start else none)
      token))

def negativeLiteral (leaf : Leaf .literal_type) : Body .literal_type Node :=
  .tag leaf.label (.mapWithContext (fun ctx (minus, _, t) =>
    let number := Node.inContext ctx t.span leaf.kind (leaf.fields t)
    Node.inContext ctx ⟨minus.span.start, t.span.stop⟩ .prefixUnaryExpression
      (.token .minus (by decide) (.child number .nil)))
    (.seq (tok .minus) (.seq .numberAhead (tok leaf.token))))

def literalTypeKeywords : List (Leaf .literal_type) :=
  [⟨⟨"null", by decide⟩, .kwNull, .nullKeyword, fun _ => .nil⟩,
   ⟨⟨"true", by decide⟩, .kwTrue, .trueKeyword, fun _ => .nil⟩,
   ⟨⟨"false", by decide⟩, .kwFalse, .falseKeyword, fun _ => .nil⟩]

def literalTypeLeaves : List (Leaf .literal_type) :=
  [numericLeaf ⟨"number", by decide⟩, bigintLeaf ⟨"bigint", by decide⟩,
   stringLeaf ⟨"string", by decide⟩,
   ⟨⟨"template", by decide⟩, .noSubstitutionTemplateLiteral, .noSubstitutionTemplateLiteral,
     fun _ => templateFields⟩]

def literalType : Body .literal_type Node :=
  let negative := Initial.Form.choice
    (negativeLiteral (numericLeaf ⟨"negative_number", by decide⟩))
    (negativeLiteral (bigintLeaf ⟨"negative_bigint", by decide⟩))
  let body := literalTypeKeywords.foldr (fun leaf rest => .choice (typeKeywordLeaf leaf) rest)
    (leafChoices literalTypeLeaves negative)
  .mapWithContext (fun ctx n => Node.inContext ctx n.span .literalType (.child n .nil)) body

end Spec.TypeScript.Full
