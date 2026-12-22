import Spec.TypeScript.Full.Rules.Signature
import Spec.TypeScript.Full.Rules.TypeParameter

namespace Spec.TypeScript.Full

open Initial (tok)

def Node.moduleNode (span : Span) (flags : Flags) (name : Node) (body : Option Node) : Node :=
  .mk span .moduleDeclaration (.optionalMany none (.child name (.optional body .nil))) flags

def Node.namespaceSegment (ctx : Initial.Context) (isNamespace : Bool) (name body : Node) : Node :=
  Node.moduleNode ⟨name.span.start, body.span.stop⟩
    { Flags.ofContext ctx with namespaceKeyword := isNamespace, nestedNamespace := true }
    name (some body)

def namespaceSegment : Body .namespace_segment Node :=
  let check : Body .namespace_segment Token := .validate (fun _ t =>
    if t.kind == .eof || Initial.NameRole.property.accepts t.kind then none else some t.span.start)
    (.peek .normal)
  .tag ⟨"dot", by decide⟩ (.map (fun (_, _, name) => name)
    (.seq (tok .dot) (.seq check (.cut (.ref .property_identifier)))))

def namespacePart (label : Alternative .namespace_body) (keyword : TokenKind) :
    Body .namespace_body Node :=
  let check : Body .namespace_body Token := .validate (fun ctx t =>
    if t.kind == .eof || typeParameterName ctx t then none else some t.span.start)
    (.guard (fun _ t => keyword != .kwModule || t.kind != .stringLiteral) (.peek .normal))
  let name : Body .namespace_body Node :=
    .map Prod.snd (.seq check (.cut (.ref .identifier_reference)))
  let block : Body .namespace_body Node :=
    .map Prod.snd (.seq (signatureDelimiter .leftBrace) (.cut (.ref .module_block)))
  .tag label (.mapWithContext (fun ctx (kw, first, rest, body) =>
    let isNamespace := keyword == .kwNamespace
    let inner := rest.foldr (Node.namespaceSegment ctx isNamespace) body
    Node.moduleNode ⟨kw.span.start, body.span.stop⟩
      { Flags.ofContext ctx with namespaceKeyword := isNamespace } first (some inner))
    (.seq (typeKeyword keyword) (.seq name (.seq (.many (.ref .namespace_segment)) block))))

def namespaceBody : Body .namespace_body Node :=
  .choice (namespacePart ⟨"module", by decide⟩ .kwModule)
    (namespacePart ⟨"namespace", by decide⟩ .kwNamespace)

def ambientModuleTail {r} : Body r (Option Node × Nat) :=
  .choice (.map (fun body => (some body, body.span.stop)) (.ref .module_block))
    (.map (fun stop => (none, stop)) (checkedStop (.ref .terminator)))

def ambientModule : Body .ambient_module Node :=
  .tag ⟨"quoted", by decide⟩ (.mapWithContext (fun ctx (kw, t, body, stop) =>
    let name := Node.inContext ctx t.span .stringLiteral (stringFields t)
    Node.moduleNode ⟨kw.span.start, stop⟩ (.ofContext ctx) name body)
    (.seq (typeKeyword .kwModule) (.seq (tok .stringLiteral) ambientModuleTail)))

def globalAugmentation : Body .global_augmentation Node :=
  .tag ⟨"global", by decide⟩ (.mapWithContext (fun ctx (_, name, body, stop) =>
    Node.moduleNode ⟨name.span.start, stop⟩
      { Flags.ofContext ctx with globalAugmentation := true } name body)
    (.seq (nextKind .kwGlobal) (.seq (.ref .identifier_reference) ambientModuleTail)))

def moduleDeclaration : Body .module_declaration Node :=
  .choice (.tag ⟨"named", by decide⟩ (.ref .namespace_body))
    (.choice (.tag ⟨"ambient", by decide⟩ (.ref .ambient_module))
      (.tag ⟨"global", by decide⟩ (.ref .global_augmentation)))

end Spec.TypeScript.Full
