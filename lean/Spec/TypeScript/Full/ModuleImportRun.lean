import Spec.TypeScript.Full.ModuleSourceRun

namespace Spec.TypeScript.Full

open Initial

def sideEffectStart (ctx : Context) (t : Token) : Bool :=
  !typeParameterName ctx t && t.kind != .star && t.kind != .leftBrace

def sideEffectSource (src : Source) (ctx : Context) (start pos d : Nat) (call : Call Value) :
    Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if sideEffectStart ctx t then sourceOperand src ctx start pos d (.importing none) call
    else .fail .miss

def importDirect (src : Source) (ctx : Context) (pos d : Nat) (call : Call Value)
    (kw first : Token) (p : Nat) (tr : Derivation) : Reply Node :=
  if selectImportPhase src ctx first = .deferred then
    markReply .import_declaration "deferred_side_effect" pos
      (prependReply (tr.append {tokens := [first]})
        (sideEffectSource src ctx kw.span.start first.span.stop d call))
  else
    markReply .import_declaration "side_effect" pos
      (prependReply tr (sideEffectSource src ctx kw.span.start p d call))

def importBranch (src : Source) (ctx : Context) (pos d : Nat) (call : Call Value)
    (kw first : Token) (p : Nat) (tr : Derivation) : Reply Node :=
  match run grammar src d .import_clause ctx p with
  | .fail .miss => importDirect src ctx pos d call kw first p tr
  | .fail why => .fail why
  | .hit clause q pre =>
    markReply .import_declaration "clause" pos (prependReply (tr.append pre)
      (sourceFrom src ctx kw.span.start q d (.importing (some clause)) true call))

def importDeclarationReply (src : Source) (ctx : Context) (pos d : Nat) (call : Call Value) :
    Reply Node :=
  match staticImportReply src ctx pos with
  | .fail why => .fail why
  | .hit (kw, first) p tr => importBranch src ctx pos d call kw first p tr

variable {src : Source} {ctx : Context} {pos start d : Nat} {call : Call Value}
  {extra : Rule → Bool} {v : Node} {first : Token}

private def clauseSource : Body .import_declaration (Option Node × Node) :=
  .map (fun (n, source) => (some n, source)) (.seq (.ref .import_clause) moduleFrom)

private def finishImport (src : Source) (ctx : Context) (start d : Nat) (call : Call Value)
    (values : Option Node × Node) (pos : Nat) :=
  sourceAttached src ctx start pos d (.importing values.1) values.2 call

private theorem eval_importPart (label : Alternative .import_declaration)
    (head : Body .import_declaration (Option Node × Node)) (active : enabled _ label ctx = true) :
    eval src (run (incremental extra) src d) ctx pos (importPart label head) =
      markReply .import_declaration label.val pos
        (bindReply (staticImportReply src ctx pos) fun pair p =>
          bindReply (eval src (run (incremental extra) src d) ctx p head)
            (finishImport src ctx pair.1.span.start d (run (incremental extra) src d))) := by
  simp only [importPart, eval_tag, ite_eq_left active, eval_importMap, eval_seq, eval_staticImport,
    eval_incremental_checkedStop, bindReply_assoc, bindReply_pure]
  congr 1
  apply congrArg (bindReply _)
  funext pair p
  apply congrArg (bindReply _)
  funext values last
  exact eval_sourceAttached (r := .import_declaration) (ctx := ctx) (start := pair.1.span.start)
    (call := run (incremental extra) src d) (d := d) (pos := last)
    (.importing values.1) values.2

private theorem eval_clauseSource :
    bindReply (eval src (run (incremental extra) src d) ctx pos clauseSource)
        (finishImport src ctx start d (run (incremental extra) src d)) =
      bindReply (run grammar src d .import_clause ctx pos) fun clause q =>
        sourceFrom src ctx start q d (.importing (some clause)) true
          (run (incremental extra) src d) := by
  have same : run (incremental extra) src d .import_clause =
      run grammar src d .import_clause := incremental_available (r := .import_clause) rfl
  simp only [clauseSource, eval_map, eval_seq, eval_moduleFrom, eval_ref, same,
    bindReply_assoc, bindReply_pure]
  apply congrArg (bindReply _)
  funext clause p
  rw [← sourceFrom_required]
  rfl

private theorem eval_sideEffectSource :
    bindReply (eval src call ctx pos sideEffectImport) (finishImport src ctx start d call) =
      sideEffectSource src ctx start pos d call := by
  rw [sideEffectImport, eval_map, eval_seq, eval, eval, sideEffectSource]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    simp only [bindReply_assoc, bindReply_pure]
    by_cases ok : sideEffectStart ctx t = true
    · rw [ite_eq_left ok]
      unfold sideEffectStart at ok
      rw [ite_eq_left ok, bindReply_pure, eval_recoverSpecifier]
      rfl
    · rw [ite_eq_right ok]
      unfold sideEffectStart at ok
      rw [ite_eq_right ok]; rfl

private theorem eval_deferredSource (hs : scan src pos .normal ctx.mode = .ok first) :
    bindReply (eval src call ctx pos (.map Prod.snd (.seq deferPhase sideEffectImport)))
        (finishImport src ctx start d call) =
      if selectImportPhase src ctx first = .deferred then
        prependReply {tokens := [first]} (sideEffectSource src ctx start first.span.stop d call)
      else .fail .miss := by
  have read : bindReply (eval src call ctx pos (.map Prod.snd (.seq deferPhase sideEffectImport)))
      (finishImport src ctx start d call) =
        bindReply (eval (owner := .import_declaration) src call ctx pos (importPhase .deferred))
          fun _ q => sideEffectSource src ctx start q d call := by
    simp only [importPhase, eval_map, eval_seq, bindReply_assoc, bindReply_pure, eval_sideEffectSource]
  rw [read, eval_importPhase hs]
  cases selectImportPhase src ctx first <;> first | rfl | exact import_bind_hit _ _ _ _

private theorem direct_choice (hs : scan src pos .normal ctx.mode = .ok first)
    (p : Nat) (tr : Derivation) :
    choiceReply (markReply .import_declaration "deferred_side_effect" p
      (prependReply tr (if selectImportPhase src ctx first = .deferred then
        prependReply {tokens := [first]} (sideEffectSource src ctx start first.span.stop d call)
        else .fail .miss)))
      (markReply .import_declaration "side_effect" p
        (prependReply tr (sideEffectSource src ctx start pos d call))) =
      if selectImportPhase src ctx first = .deferred then
        markReply .import_declaration "deferred_side_effect" p
          (prependReply (tr.append {tokens := [first]})
            (sideEffectSource src ctx start first.span.stop d call))
      else markReply .import_declaration "side_effect" p
        (prependReply tr (sideEffectSource src ctx start pos d call)) := by
  split
  next h =>
    have kind : first.kind = .kwDefer := by
      unfold selectImportPhase at h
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
    run (incremental extra) src (d + 1) .import_declaration ctx pos =
      importDeclarationReply src ctx pos d (run (incremental extra) src d) := by
  rw [run, incremental_step (body := importDeclaration) on rfl]
  change eval src (run (incremental extra) src d) ctx pos importDeclaration = _
  change eval _ _ _ _ (.choice (importPart ⟨"clause", by decide⟩ clauseSource)
    (.choice (importPart ⟨"deferred_side_effect", by decide⟩ (.map Prod.snd (.seq deferPhase sideEffectImport)))
      (importPart ⟨"side_effect", by decide⟩ sideEffectImport))) = _
  rw [eval_choice, eval_importPart ⟨"clause", by decide⟩ clauseSource rfl, eval_choice,
    eval_importPart ⟨"deferred_side_effect", by decide⟩ _ rfl,
    eval_importPart ⟨"side_effect", by decide⟩ _ rfl, importDeclarationReply]
  cases h : staticImportReply src ctx pos with
  | fail why => cases why <;> rfl
  | hit pair p tr =>
    obtain ⟨kw, first⟩ := pair
    have hs := staticImport_seen h
    simp only [import_bind_hit, eval_clauseSource, eval_deferredSource hs, eval_sideEffectSource,
      importBranch]
    cases run grammar src d .import_clause ctx p with
    | fail why =>
      cases why <;> try rfl
      exact direct_choice hs pos tr
    | hit clause q pre =>
      simp only [import_bind_hit, prependReply_append]
      exact marked_choice (sourceFrom_committed (.inl rfl)) _ _ _ _ _

end Spec.TypeScript.Full
