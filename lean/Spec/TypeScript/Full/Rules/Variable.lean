import Spec.TypeScript.Full.Rules.Binding
import Spec.TypeScript.Full.Rules.Parameter
import Spec.TypeScript.Full.Rules.Signature

namespace Spec.TypeScript.Full

open Initial (Items opt tok)

def letLead {r} : Body r Token :=
  .map Prod.fst (.seq (tok .kwLet) (.guard (fun _ t =>
    Initial.NameRole.ordinary.accepts t.kind || t.kind == .leftBrace || t.kind == .leftBracket)
    (.peek .normal)))

def constLead {r} : Body r Token :=
  .map Prod.fst (.seq (tok .kwConst) (.negative (tok .kwEnum)))

def resourceLead {r} (inLoop : Bool) : Body r Token :=
  let named : Body r Token := .guard (fun _ t =>
    !t.precedingLineBreak && (Initial.NameRole.ordinary.accepts t.kind || t.kind == .leftBrace) &&
      !(inLoop && t.kind == .kwOf)) (.peek .normal)
  let boundOf : Body r Token := .map Prod.fst (.seq (tok .kwOf)
    (.guard (fun _ t => t.kind == .equal || t.kind == .semicolon || t.kind == .colon) (.peek .normal)))
  .map Prod.fst (.seq (tok .kwUsing) (if inLoop then .choice named boundOf else named))

def awaitUsingLead {r} : Body r Token :=
  .map Prod.fst (.seq (tok .kwAwait) (resourceLead false))

def variableLead {r} : Body r Token :=
  .choice (tok .kwVar) (.choice letLead (.choice constLead
    (.choice (resourceLead false) awaitUsingLead)))

def definiteAssignment : Body .definite_assignment Node :=
  .tag ⟨"bang", by decide⟩ (.mapWithContext (fun ctx t =>
    Node.inContext ctx t.span .exclamationToken .nil)
    (.guard (fun _ t => !t.precedingLineBreak) (tok .bang)))

def variableBinding {r} (allowBang : Bool) : Body r Node :=
  let name : Body r (Node × Option Node) :=
    .suffix (fun ctx n => allowBang && ctx.flags.allowIn && n.kind == .identifier)
      (.ref .binding_name) (.ref .definite_assignment)
  .mapWithContext (fun ctx ((id, bang), ty, value, stop) =>
    Node.inContext ctx ⟨id.span.start, stop⟩ .variableDeclaration
      (.child id (.optional bang (.optional ty (.optional value .nil)))))
    (.seq name (.seq (opt (.ref .annotation)) (.seq (opt (.ref .initializer)) .here)))

def variableDeclaration : Body .variable_declaration Node :=
  .tag ⟨"binding", by decide⟩ (variableBinding true)

def declarationItems {r} : Body r (Items Node × Bool) :=
  let missing : Body r Unit := .look (.seq (tok .kwOf) (.seq referenceToken (tok .rightParen)))
  .choice (.map (fun (p, _) => (⟨⟨p, p⟩, [], false⟩, true)) (.seq .here missing))
    (.map (fun items => (items, false)) (.commaItems (.ref .variable_declaration) true true))

def variableList {r} (kind : DeclarationKind) (first : Body r Token) : Body r Node :=
  .mapWithContext (fun ctx (kw, items, missing) =>
    Node.mk ⟨kw.span.start, items.span.stop⟩ .variableDeclarationList (.many items .nil)
      { Flags.ofContext ctx with declarationKind := some kind, missingDeclarations := missing })
    (.seq first declarationItems)

def usingDeclaration : Body .using_declaration Node :=
  .tag ⟨"using", by decide⟩ (variableList .usingResource (typeKeyword .kwUsing))

def awaitUsingDeclaration : Body .await_using_declaration Node :=
  .tag ⟨"await_using", by decide⟩ (variableList .awaitUsing
    (.map Prod.fst (.seq (typeKeyword .kwAwait) (typeKeyword .kwUsing))))

def declarationList : Body .declaration_list Node :=
  .choice (.tag ⟨"var", by decide⟩ (variableList .var (typeKeyword .kwVar)))
    (.choice (.tag ⟨"let", by decide⟩ (variableList .letBinding (typeKeyword .kwLet)))
      (.choice (.tag ⟨"const", by decide⟩ (variableList .const (typeKeyword .kwConst)))
        (.choice (.tag ⟨"using", by decide⟩ (.ref .using_declaration))
          (.tag ⟨"await_using", by decide⟩ (.ref .await_using_declaration)))))

def variablePart (label : Alternative .variable_statement) (lead : Body .variable_statement Token) :
    Body .variable_statement Node :=
  .tag label (.mapWithContext (fun ctx (_, decls, stop) =>
    Node.inContext ctx ⟨decls.span.start, stop⟩ .variableStatement (.optionalMany none (.child decls .nil)))
    (.seq (.look lead) (.seq (.within .allowIn (.ref .declaration_list)) (checkedStop (.ref .terminator)))))

def variableStatement : Body .variable_statement Node :=
  .choice (variablePart ⟨"var", by decide⟩ (tok .kwVar))
    (.choice (variablePart ⟨"let", by decide⟩ letLead)
      (.choice (variablePart ⟨"const", by decide⟩ constLead)
        (.choice (variablePart ⟨"using", by decide⟩ (resourceLead false))
          (variablePart ⟨"await_using", by decide⟩ awaitUsingLead))))

end Spec.TypeScript.Full
