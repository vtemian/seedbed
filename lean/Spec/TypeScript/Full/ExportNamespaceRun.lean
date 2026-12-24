import Spec.TypeScript.Full.JumpRun
import Spec.TypeScript.Full.NamespaceWordEval

namespace Spec.TypeScript.Full

open Initial

def exportKeywordReply (src : Source) (ctx : Context) (pos : Nat) (k : TokenKind)
    (required : Bool) : Reply Token :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = k then
      if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
        .fail (.syntaxError t.span.start)
      else .hit t t.span.stop { tokens := [t] }
    else if required then .fail (.syntaxError t.span.start) else .fail .miss

def exportNamespaceFinish (ctx : Context) (pos : Nat) (kw asToken ns : Token) (name : Node)
    (first : Derivation) : Reply Nat → Reply Node
  | .fail reason => .fail reason
  | .hit stop last rest =>
    .hit (Node.inContext ctx ⟨kw.span.start, stop⟩ .namespaceExportDeclaration
      (.optionalMany none (.child name .nil))) last
      ⟨kw :: asToken :: ns :: (first.append rest).tokens,
        ⟨.namespace_export_declaration, "namespace", pos, last⟩ :: (first.append rest).marks⟩

def exportNamespaceTail (src : Source) (ctx : Context) (pos d : Nat) (kw asToken ns : Token) :
    Reply Node :=
  match namespaceNameReply src ctx ns.span.stop false
      (run grammar src d .identifier_reference ctx ns.span.stop) with
  | .fail reason => .fail reason
  | .hit name next first =>
    exportNamespaceFinish ctx pos kw asToken ns name first (checkedStopReply src ctx next d)

def exportNamespaceReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  match exportKeywordReply src ctx pos .kwExport false with
  | .fail reason => .fail reason
  | .hit kw _ _ =>
    match exportKeywordReply src ctx kw.span.stop .kwAs false with
    | .fail reason => .fail reason
    | .hit asToken _ _ =>
      match exportKeywordReply src ctx asToken.span.stop .kwNamespace true with
      | .fail reason => .fail reason
      | .hit ns _ _ => exportNamespaceTail src ctx pos d kw asToken ns

variable {src : Source} {ctx : Context} {pos : Nat} {call : Call Value} {r : Rule}

theorem exportKeywordReply_hit {k : TokenKind} {required : Bool} {t : Token} {stop : Nat}
    {tr : Derivation} (hit : exportKeywordReply src ctx pos k required = .hit t stop tr) :
    scan src pos .normal ctx.mode = .ok t ∧ t.kind = k ∧ stop = t.span.stop ∧
      tr = { tokens := [t] } := by
  unfold exportKeywordReply at hit
  split at hit
  · contradiction
  next word hs =>
    split at hit
    next hk =>
      split at hit
      · contradiction
      cases hit
      exact ⟨hs, hk, rfl, rfl⟩
    · split at hit <;> contradiction

private theorem eval_exportKeyword (k : TokenKind) (hn : k ≠ .eof) :
    eval (owner := r) src call ctx pos (typeKeyword k) = exportKeywordReply src ctx pos k false := by
  rw [eval_typeKeyword k hn, exportKeywordReply]
  cases scan src pos .normal ctx.mode <;> rfl

private theorem eval_namespaceKeyword :
    eval (owner := r) src call ctx pos (moduleKeyword .kwNamespace) =
      exportKeywordReply src ctx pos .kwNamespace true := by
  rw [eval_moduleKeyword .kwNamespace (by decide), exportKeywordReply]
  cases scan src pos .normal ctx.mode <;> rfl

theorem run_namespace_export_declaration (d : Nat) :
    run grammar src (d + 1) .namespace_export_declaration ctx pos =
      exportNamespaceReply src ctx pos d := by
  change eval src (run grammar src d) ctx pos namespaceExportDeclaration = _
  rw [namespaceExportDeclaration, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval,
    eval_exportKeyword .kwExport (by decide), exportNamespaceReply]
  cases hk : exportKeywordReply src ctx pos .kwExport false with
  | fail => rfl
  | hit kw stop tr =>
    obtain ⟨_, _, rfl, rfl⟩ := exportKeywordReply_hit hk
    simp only
    rw [eval, eval_exportKeyword .kwAs (by decide)]
    cases ha : exportKeywordReply src ctx kw.span.stop .kwAs false with
    | fail => rfl
    | hit asToken stop tr =>
      obtain ⟨_, _, rfl, rfl⟩ := exportKeywordReply_hit ha
      simp only
      rw [eval, eval_namespaceKeyword]
      cases hn : exportKeywordReply src ctx asToken.span.stop .kwNamespace true with
      | fail => rfl
      | hit ns stop tr =>
        obtain ⟨_, _, rfl, rfl⟩ := exportKeywordReply_hit hn
        simp only
        rw [eval, eval_moduleIdentifier, exportNamespaceTail]
        cases namespaceNameReply src ctx ns.span.stop false
            (run grammar src d .identifier_reference ctx ns.span.stop) with
        | fail => rfl
        | hit name next first =>
          simp only [eval_checkedStop]
          cases checkedStopReply src ctx next d <;> rfl

end Spec.TypeScript.Full
