import Spec.TypeScript.Full.Rules.Keywords

namespace Spec.TypeScript.Full

open Initial (opt tok)

def modifierKeywords : List (Leaf .modifier) :=
  [⟨⟨"abstract", by decide⟩, .kwAbstract, .abstractKeyword, fun _ => .nil⟩,
   ⟨⟨"accessor", by decide⟩, .kwAccessor, .accessorKeyword, fun _ => .nil⟩,
   ⟨⟨"async", by decide⟩, .kwAsync, .asyncKeyword, fun _ => .nil⟩,
   ⟨⟨"const", by decide⟩, .kwConst, .constKeyword, fun _ => .nil⟩,
   ⟨⟨"declare", by decide⟩, .kwDeclare, .declareKeyword, fun _ => .nil⟩,
   ⟨⟨"default", by decide⟩, .kwDefault, .defaultKeyword, fun _ => .nil⟩,
   ⟨⟨"export", by decide⟩, .kwExport, .exportKeyword, fun _ => .nil⟩,
   ⟨⟨"in", by decide⟩, .kwIn, .inKeyword, fun _ => .nil⟩,
   ⟨⟨"out", by decide⟩, .kwOut, .outKeyword, fun _ => .nil⟩,
   ⟨⟨"override", by decide⟩, .kwOverride, .overrideKeyword, fun _ => .nil⟩,
   ⟨⟨"private", by decide⟩, .kwPrivate, .privateKeyword, fun _ => .nil⟩,
   ⟨⟨"protected", by decide⟩, .kwProtected, .protectedKeyword, fun _ => .nil⟩,
   ⟨⟨"public", by decide⟩, .kwPublic, .publicKeyword, fun _ => .nil⟩,
   ⟨⟨"readonly", by decide⟩, .kwReadonly, .readonlyKeyword, fun _ => .nil⟩]

def staticModifier : Leaf .modifier :=
  ⟨⟨"static", by decide⟩, .kwStatic, .staticKeyword, fun _ => .nil⟩

def canFollowModifier (t : Token) : Bool :=
  propertyWord t || t.kind == .stringLiteral || t.kind == .numericLiteral ||
    t.kind == .bigIntLiteral || t.kind == .leftBracket || t.kind == .leftBrace ||
    t.kind == .star || t.kind == .ellipsis

def canFollowExport (t : Token) : Bool :=
  t.kind == .at || (t.kind != .star && t.kind != .kwAs && t.kind != .leftBrace && canFollowModifier t)

private def following {r} (test : Token → Bool) : Body r Unit :=
  .map (fun _ => ()) (.guard (fun _ t => test t) (.peek .normal))

private def defaultPair {r} (first second : TokenKind) : Body r Unit :=
  .map Prod.snd (.seq (tok first) (following fun t => !t.precedingLineBreak && t.kind == second))

def defaultFollow {r} : Body r Unit :=
  .choice (following fun t => t.kind == .kwClass || t.kind == .kwFunction ||
      t.kind == .kwInterface || t.kind == .at)
    (.choice (defaultPair .kwAbstract .kwClass) (defaultPair .kwAsync .kwFunction))

def exportFollow : Body .modifier Unit :=
  .choice (.map Prod.snd (.seq (tok .kwDefault) defaultFollow))
    (.choice (.map Prod.snd (.seq (tok .kwType) (following canFollowExport)))
      (following fun t => t.kind != .kwDefault && t.kind != .kwType && canFollowExport t))

def constFollows (ctx : Initial.Context) (t : Token) : Bool :=
  if ctx.flags.permitConstModifier then !t.precedingLineBreak && canFollowModifier t
  else t.kind == .kwEnum

def modifierFollow : TokenKind → Body .modifier Unit
  | .kwConst => .map (fun _ => ()) (.guard constFollows (.peek .normal))
  | .kwDefault => defaultFollow
  | .kwExport => exportFollow
  | .kwStatic => .map (fun _ => ()) (.guard (fun ctx t =>
      canFollowModifier t && !(ctx.flags.stopAtStaticBlock && t.kind == .leftBrace)) (.peek .normal))
  | _ => following fun t => !t.precedingLineBreak && canFollowModifier t

def modifierForm (leaf : Leaf .modifier) : Body .modifier Node :=
  .tag leaf.label (.mapWithContext (fun ctx t => Node.inContext ctx t.span leaf.kind (leaf.fields t))
    (.validate (fun ctx t =>
      if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then some t.span.start else none)
      (.map Prod.fst (.seq (tok leaf.token) (.look (modifierFollow leaf.token))))))

def modifier : Body .modifier Node :=
  modifierKeywords.foldr (fun leaf rest => .choice (modifierForm leaf) rest)
    (modifierForm staticModifier)

def nonStaticModifier {r} : Body r Node :=
  .map Prod.snd (.seq (.guard (fun _ t => t.kind != .kwStatic) (.peek .normal)) (.ref .modifier))

def modifierChunk : Body .modifier_list (List Node) :=
  .map (fun (head, rest) => head :: rest) (.seq (.ref .modifier) (.many nonStaticModifier))

def isStaticModifier (n : Node) : Bool := n.kind == .staticKeyword

def modifierList : Body .modifier_list (Initial.Items Node) :=
  .tag ⟨"keywords", by decide⟩ (.map (fun (start, (first, more), stop) =>
    ⟨⟨start, stop⟩, first ++ more.getD [], false⟩)
    (.seq .here (.seq (.suffix (fun _ first => !first.any isStaticModifier) modifierChunk modifierChunk)
      .here)))

def trailingModifiers {r} : Body r (List Node) :=
  .map (fun (ds, ns) => ds.values ++ ns) (.seq (.ref .decorator_list) (.many nonStaticModifier))

def keywordGroups {r} : Body r (List Node) :=
  .map (fun ((first, more), last) =>
    first.values ++ more.getD [] ++ (last.map Initial.Items.values).getD [])
    (.suffix (fun _ (first, more) => more.isSome && !first.values.any isStaticModifier)
      (.seq (.ref .modifier_list) (opt trailingModifiers)) (.ref .modifier_list))

def modifierGroups {r} : Body r (Initial.Items Node) :=
  let decorated : Body r (List Node) :=
    .map (fun (ds, rest) => ds.values ++ rest.getD []) (.seq (.ref .decorator_list) (opt keywordGroups))
  .map (fun (start, values, stop) => ⟨⟨start, stop⟩, values, false⟩)
    (.seq .here (.seq (.choice decorated keywordGroups) .here))

def memberModifiers {r} : Body r (Option (Initial.Items Node)) :=
  .choice (.map (fun _ => none) (.guard (fun ctx _ => ctx.flags.classMember.isSome) .context))
    (opt modifierGroups)

end Spec.TypeScript.Full
