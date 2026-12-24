import Spec.TypeScript.Full.ReadJump
import Spec.TypeScript.Full.ReadNamespaceWordEval
import Spec.TypeScript.Full.ExportNamespaceRun

namespace Spec.TypeScript.Full.Read

open Initial

def exportKeywordReply (src : Input) (ctx : Context) (pos : Nat) (k : TokenKind)
    (required : Bool) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = k then
      if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
        .fail (.syntaxError t.span.start)
      else .hit t t.span.stop { tokens := [t] }
    else if required then .fail (.syntaxError t.span.start) else .fail .miss

def exportNamespaceTail (src : Input) (ctx : Context) (pos d : Nat) (kw asToken ns : Token) :
    Reply Node :=
  match namespaceNameReply src ctx ns.span.stop false
      (Read.run grammar src d .identifier_reference ctx ns.span.stop) with
  | .fail reason => .fail reason
  | .hit name next first =>
    exportNamespaceFinish ctx pos kw asToken ns name first (checkedStopReply src ctx next d)

def exportNamespaceReply (src : Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  match exportKeywordReply src ctx pos .kwExport false with
  | .fail reason => .fail reason
  | .hit kw _ _ =>
    match exportKeywordReply src ctx kw.span.stop .kwAs false with
    | .fail reason => .fail reason
    | .hit asToken _ _ =>
      match exportKeywordReply src ctx asToken.span.stop .kwNamespace true with
      | .fail reason => .fail reason
      | .hit ns _ _ => exportNamespaceTail src ctx pos d kw asToken ns

variable {src : Input} {ctx : Context} {pos : Nat} {call : Call Value} {r : Rule}

theorem exportKeywordReply_hit {k : TokenKind} {required : Bool} {t : Token} {stop : Nat}
    {tr : Derivation} (hit : exportKeywordReply src ctx pos k required = .hit t stop tr) :
    Read.scan src pos .normal ctx.mode = .ok t ∧ t.kind = k ∧ stop = t.span.stop ∧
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
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (typeKeyword k) =
      exportKeywordReply src ctx pos k false := by
  rw [eval_typeKeyword (src := src) k hn, exportKeywordReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> rfl

private theorem eval_namespaceKeyword :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (moduleKeyword .kwNamespace) =
      exportKeywordReply src ctx pos .kwNamespace true := by
  rw [eval_moduleKeyword (src := src) .kwNamespace (by decide), exportKeywordReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> rfl

theorem run_namespace_export_declaration (d : Nat) :
    Read.run grammar src (d + 1) .namespace_export_declaration ctx pos =
      exportNamespaceReply src ctx pos d := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos namespaceExportDeclaration = _
  rw [namespaceExportDeclaration, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval,
    eval_exportKeyword (src := src) .kwExport (by decide), exportNamespaceReply]
  cases hk : exportKeywordReply src ctx pos .kwExport false with
  | fail => rfl
  | hit kw stop tr =>
    obtain ⟨_, _, rfl, rfl⟩ := exportKeywordReply_hit hk
    simp only
    rw [Doc.eval, eval_exportKeyword (src := src) .kwAs (by decide)]
    cases ha : exportKeywordReply src ctx kw.span.stop .kwAs false with
    | fail => rfl
    | hit asToken stop tr =>
      obtain ⟨_, _, rfl, rfl⟩ := exportKeywordReply_hit ha
      simp only
      rw [Doc.eval, eval_namespaceKeyword (src := src)]
      cases hn : exportKeywordReply src ctx asToken.span.stop .kwNamespace true with
      | fail => rfl
      | hit ns stop tr =>
        obtain ⟨_, _, rfl, rfl⟩ := exportKeywordReply_hit hn
        simp only
        rw [Doc.eval, eval_moduleIdentifier (src := src), exportNamespaceTail]
        cases namespaceNameReply src ctx ns.span.stop false
            (Read.run grammar src d .identifier_reference ctx ns.span.stop) with
        | fail => rfl
        | hit name next first =>
          simp only [eval_checkedStop (src := src)]
          cases checkedStopReply src ctx next d <;> rfl

end Spec.TypeScript.Full.Read
