import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadImportClauseRun
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ModuleSourceRun

namespace Spec.TypeScript.Full

open Initial

def sideEffectStart (ctx : Context) (t : Token) : Bool :=
  !typeParameterName ctx t && t.kind != .star && t.kind != .leftBrace

def sideEffectSource (src : Read.Input) (ctx : Context) (start pos d : Nat) (call : Call Value) :
    Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if sideEffectStart ctx t then sourceOperand src ctx start pos d (.importing none) call
    else .fail .miss

def importDirect (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (kw first : Token) (p : Nat) (tr : Derivation) : Reply Node :=
  if Read.selectImportPhase src ctx first = .deferred then
    markReply .import_declaration "deferred_side_effect" pos
      (prependReply (tr.append {tokens := [first]})
        (sideEffectSource src ctx kw.span.start first.span.stop d call))
  else
    markReply .import_declaration "side_effect" pos
      (prependReply tr (sideEffectSource src ctx kw.span.start p d call))

def importBranch (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (kw first : Token) (p : Nat) (tr : Derivation) : Reply Node :=
  match Read.run grammar src d .import_clause ctx p with
  | .fail .miss => importDirect src ctx pos d call kw first p tr
  | .fail why => .fail why
  | .hit clause q pre =>
    markReply .import_declaration "clause" pos (prependReply (tr.append pre)
      (sourceFrom src ctx kw.span.start q d (.importing (some clause)) true call))

def importDeclarationReply (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value) :
    Reply Node :=
  match staticImportReply src ctx pos with
  | .fail why => .fail why
  | .hit (kw, first) p tr => importBranch src ctx pos d call kw first p tr

variable {src : Read.Input} {ctx : Context} {pos start d : Nat} {call : Call Value}
  {extra : Rule → Bool} {v : Node} {first : Token}

private def clauseSource : Body .import_declaration (Option Node × Node) :=
  .map (fun (n, source) => (some n, source)) (.seq (.ref .import_clause) moduleFrom)

private def finishImport (src : Read.Input) (ctx : Context) (start d : Nat) (call : Call Value)
    (values : Option Node × Node) (pos : Nat) :=
  sourceAttached src ctx start pos d (.importing values.1) values.2 call

private theorem eval_importPart (label : Alternative .import_declaration)
    (head : Body .import_declaration (Option Node × Node)) (active : enabled _ label ctx = true) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (importPart label head) =
      markReply .import_declaration label.val pos
        (bindReply (staticImportReply src ctx pos) fun pair p =>
          bindReply (Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx p head)
            (finishImport src ctx pair.1.span.start d (Read.run (incremental extra) src d))) := by
  simp only [importPart, Doc.eval_tag, ite_eq_left active, Doc.eval_importMap, Doc.eval_seq, eval_staticImport (src := src),
    eval_incremental_checkedStop (src := src), bindReply_assoc, bindReply_pure]
  congr 1
  apply congrArg (bindReply _)
  funext pair p
  apply congrArg (bindReply _)
  funext values last
  exact eval_sourceAttached (src := src) (r := .import_declaration) (ctx := ctx) (start := pair.1.span.start)
    (call := Read.run (incremental extra) src d) (d := d) (pos := last)
    (.importing values.1) values.2

private theorem eval_clauseSource :
    bindReply (Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos clauseSource)
        (finishImport src ctx start d (Read.run (incremental extra) src d)) =
      bindReply (Read.run grammar src d .import_clause ctx pos) fun clause q =>
        sourceFrom src ctx start q d (.importing (some clause)) true
          (Read.run (incremental extra) src d) := by
  have same : Read.run (incremental extra) src d .import_clause =
      Read.run grammar src d .import_clause := Read.incremental_available (r := .import_clause) rfl
  simp only [clauseSource, Doc.eval_map, Doc.eval_seq, eval_moduleFrom (src := src), Doc.eval_ref, same,
    bindReply_assoc, bindReply_pure]
  apply congrArg (bindReply _)
  funext clause p
  rw [← sourceFrom_required]
  rfl

private theorem eval_sideEffectSource :
    bindReply (Doc.eval src.entry src.bytes call ctx pos sideEffectImport) (finishImport src ctx start d call) =
      sideEffectSource src ctx start pos d call := by
  rw [sideEffectImport, Doc.eval_map, Doc.eval_seq, Doc.eval, Doc.eval, sideEffectSource]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    simp only [bindReply_assoc, bindReply_pure]
    by_cases ok : sideEffectStart ctx t = true
    · rw [ite_eq_left ok]
      unfold sideEffectStart at ok
      rw [ite_eq_left ok, bindReply_pure, eval_recoverSpecifier (src := src)]
      rfl
    · rw [ite_eq_right ok]
      unfold sideEffectStart at ok
      rw [ite_eq_right ok]; rfl

private theorem eval_deferredSource (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok first) :
    bindReply (Doc.eval src.entry src.bytes call ctx pos (.map Prod.snd (.seq deferPhase sideEffectImport)))
        (finishImport src ctx start d call) =
      if Read.selectImportPhase src ctx first = .deferred then
        prependReply {tokens := [first]} (sideEffectSource src ctx start first.span.stop d call)
      else .fail .miss := by
  have read : bindReply (Doc.eval src.entry src.bytes call ctx pos (.map Prod.snd (.seq deferPhase sideEffectImport)))
      (finishImport src ctx start d call) =
        bindReply (Doc.eval (owner := .import_declaration) src.entry src.bytes call ctx pos (importPhase .deferred))
          fun _ q => sideEffectSource src ctx start q d call := by
    simp only [importPhase, Doc.eval_map, Doc.eval_seq, bindReply_assoc, bindReply_pure, eval_sideEffectSource (src := src)]
  rw [read, Read.eval_importPhase (src := src) hs]
  cases Read.selectImportPhase src ctx first <;> first | rfl | exact import_bind_hit _ _ _ _

private theorem direct_choice (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok first)
    (p : Nat) (tr : Derivation) :
    choiceReply (markReply .import_declaration "deferred_side_effect" p
      (prependReply tr (if Read.selectImportPhase src ctx first = .deferred then
        prependReply {tokens := [first]} (sideEffectSource src ctx start first.span.stop d call)
        else .fail .miss)))
      (markReply .import_declaration "side_effect" p
        (prependReply tr (sideEffectSource src ctx start pos d call))) =
      if Read.selectImportPhase src ctx first = .deferred then
        markReply .import_declaration "deferred_side_effect" p
          (prependReply (tr.append {tokens := [first]})
            (sideEffectSource src ctx start first.span.stop d call))
      else markReply .import_declaration "side_effect" p
        (prependReply tr (sideEffectSource src ctx start pos d call)) := by
  split
  next h =>
    have kind : first.kind = .kwDefer := by
      unfold Read.selectImportPhase at h
      split at h
      · split at h <;> contradiction
      split at h
      · assumption
      · contradiction
    have denied : sideEffectStart ctx first = false := by
      rw [sideEffectStart, typeParameterName, kind]
      rw [show Initial.NameRole.ordinary.accepts .kwDefer = true by decide +kernel]
      unfold Initial.Context.permitsReference
      cases ctx.flags.awaitContext <;> cases ctx.flags.yieldContext <;> rfl
    rw [prependReply_append, show sideEffectSource src ctx start pos d call = .fail .miss by
      simp [sideEffectSource, hs, denied]]
    exact module_last_choice _
  · rfl

theorem marked_choice {a : Reply Node} (no : a ≠ .fail .miss) (r : Rule) (label : String)
    (pos : Nat) (tr : Derivation) (b : Reply Node) :
    choiceReply (markReply r label pos (prependReply tr a)) b =
      markReply r label pos (prependReply tr a) := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> first | rfl | exact False.elim (no rfl)

theorem run_incremental_import_declaration (d : Nat) (on : extra .import_declaration = true) :
    Read.run (incremental extra) src (d + 1) .import_declaration ctx pos =
      importDeclarationReply src ctx pos d (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := importDeclaration) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos importDeclaration = _
  change Doc.eval _ _ _ _ _ (.choice (importPart ⟨"clause", by decide⟩ clauseSource)
    (.choice (importPart ⟨"deferred_side_effect", by decide⟩ (.map Prod.snd (.seq deferPhase sideEffectImport)))
      (importPart ⟨"side_effect", by decide⟩ sideEffectImport))) = _
  rw [Doc.eval_choice, eval_importPart (src := src) ⟨"clause", by decide⟩ clauseSource rfl, Doc.eval_choice,
    eval_importPart (src := src) ⟨"deferred_side_effect", by decide⟩ _ rfl,
    eval_importPart (src := src) ⟨"side_effect", by decide⟩ _ rfl, importDeclarationReply]
  cases h : staticImportReply src ctx pos with
  | fail why => cases why <;> rfl
  | hit pair p tr =>
    obtain ⟨kw, first⟩ := pair
    have hs := staticImport_seen h
    simp only [import_bind_hit, eval_clauseSource (src := src), eval_deferredSource (src := src) hs, eval_sideEffectSource (src := src),
      importBranch]
    cases Read.run grammar src d .import_clause ctx p with
    | fail why =>
      cases why <;> try rfl
      exact direct_choice hs pos tr
    | hit clause q pre =>
      simp only [import_bind_hit, prependReply_append]
      exact marked_choice (sourceFrom_committed (.inl rfl)) _ _ _ _ _

end Spec.TypeScript.Full
