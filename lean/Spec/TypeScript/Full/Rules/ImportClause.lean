import Spec.TypeScript.Full.Rules.ModuleAttributes

namespace Spec.TypeScript.Full

open Initial (opt tok)

def namespaceImport : Body .namespace_import Node :=
  .tag ⟨"star", by decide⟩ (.mapWithContext (fun ctx (star, _, name) =>
    Node.inContext ctx ⟨star.span.start, name.span.stop⟩ .namespaceImport (.child name .nil))
    (.seq (tok .star) (.seq (moduleKeyword .kwAs) moduleIdentifier)))

def namedBindings : Body .named_bindings Node :=
  .choice (.tag ⟨"namespace", by decide⟩ (.ref .namespace_import))
    (.tag ⟨"named", by decide⟩ (.ref .named_imports))

inductive ImportPhase where
  | ordinary | typeOnly | deferred
  deriving DecidableEq

def ImportPhase.token : ImportPhase → Option TokenKind
  | .ordinary => none
  | .typeOnly => some .kwType
  | .deferred => some .kwDefer

theorem ImportPhase.token_allowed (p : ImportPhase) :
    ∀ t ∈ p.token, t ∈ [TokenKind.kwType, .kwDefer] := by
  cases p <;> simp [token]

def importTypePhase {r} : Body r Token :=
  let word : Body r Token := .guard (fun _ t => t.kind != .kwFrom) referenceToken
  let fromName : Body r Token := .map Prod.fst
    (.seq (tok .kwFrom) (.choice (tok .kwFrom) (tok .equal)))
  let names := Initial.Form.choice word fromName
  .map Prod.fst (.seq (tok .kwType)
    (.look (.choice names (.choice (tok .star) (tok .leftBrace)))))

def deferPhase {r} : Body r Token :=
  let exception : Body r Token := .choice (tok .comma)
    (.choice (tok .equal) (.map Prod.fst (.seq (tok .kwFrom) (tok .stringLiteral))))
  .map Prod.fst (.seq (tok .kwDefer) (.negative exception))

def importPhase {r} : ImportPhase → Body r Unit
  | .ordinary => .negative (.choice importTypePhase deferPhase)
  | .typeOnly => .map (fun _ => ()) importTypePhase
  | .deferred => .map (fun _ => ()) deferPhase

def importBindings : Body .import_clause (Option Node × Option Node) :=
  let tail : Body .import_clause Node := .map Prod.snd
    (.seq (tok .comma) (.cut (.ref .named_bindings)))
  .choice (.map (fun (n, rest) => (some n, rest)) (.seq (.ref .identifier_reference) (opt tail)))
    (.map (fun ns => (none, some ns)) (.ref .named_bindings))

def Node.importClause (ctx : Initial.Context) (span : Span) (phase : ImportPhase)
    (name names : Option Node) : Node :=
  Node.inContext ctx span .importClause
    (.flag (phase == .typeOnly) (.optionalToken phase.token phase.token_allowed
      (.optional name (.optional names .nil))))

def clausePart (label : Alternative .import_clause) (phase : ImportPhase) : Body .import_clause Node :=
  .tag label (.mapWithContext (fun ctx (t, _, (name, names), stop) =>
    Node.importClause ctx ⟨t.span.start, stop⟩ phase name names)
    (.seq (.peek .normal) (.seq (importPhase phase) (.seq importBindings .here))))

def importClause : Body .import_clause Node :=
  .choice (clausePart ⟨"type", by decide⟩ .typeOnly)
    (.choice (clausePart ⟨"defer", by decide⟩ .deferred) (clausePart ⟨"ordinary", by decide⟩ .ordinary))

end Spec.TypeScript.Full
