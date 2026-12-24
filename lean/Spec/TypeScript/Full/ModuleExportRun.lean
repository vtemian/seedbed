import Spec.TypeScript.Full.ModuleExportSource
import Spec.TypeScript.Full.ModuleImportRun

namespace Spec.TypeScript.Full

open Initial

def reExportStar (src : Source) (ctx : Context) (pos d : Nat) (call : Call Value)
    (start : Nat) (typed : Bool) (tr : Derivation) (star : Token) : Reply Node :=
  let c := ctx.enter .exportBody
  let next := scan src star.span.stop .normal c.mode
  if (match next with | .ok t => t.kind == .kwAs | .error _ => false) = true then .fail .miss
  else markReply .export_declaration "star" pos
    (prependReply (tr.append {tokens := [star]})
      (sourceFrom src ctx start star.span.stop d (.exporting typed none) true call))

def reExportNames (src : Source) (ctx : Context) (pos d : Nat) (call : Call Value)
    (start p : Nat) (typed : Bool) (tr : Derivation) (t : Token) (star : Bool) : Reply Node :=
  match run grammar src d .export_clause (ctx.enter .exportBody) p with
  | .fail .miss =>
    if star then reExportStar src ctx pos d call start typed tr t else .fail .miss
  | .fail why => .fail why
  | .hit clause q inner =>
    markReply .export_declaration (if star then "namespace" else "named") pos
      (prependReply (tr.append inner)
        (sourceFrom src ctx start q d (.exporting typed (some clause)) star call))

def reExportRoute (src : Source) (ctx : Context) (pos d : Nat) (call : Call Value)
    (start p : Nat) (typed : Bool) (tr : Derivation) : Reply Node :=
  match scan src p .normal (ctx.enter .exportBody).mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftBrace then reExportNames src ctx pos d call start p typed tr t false
    else if t.kind = .star then reExportNames src ctx pos d call start p typed tr t true
    else .fail .miss

def reExportPhase (src : Source) (ctx : Context) (pos d : Nat) (call : Call Value)
    (start p : Nat) (tr : Derivation) : Reply Node :=
  match importWord src (ctx.enter .exportBody) p .kwType with
  | .fail .miss => reExportRoute src ctx pos d call start p false tr
  | .fail why => .fail why
  | .hit _ q marker => reExportRoute src ctx pos d call start q true (tr.append marker)

def reExportReply (src : Source) (ctx : Context) (pos d : Nat) (call : Call Value) : Reply Node :=
  match importWord src ctx pos .kwExport with
  | .fail why => .fail why
  | .hit kw p tr => reExportPhase src ctx pos d call kw.span.start p tr

variable {src : Source} {ctx : Context} {pos start p d : Nat} {call : Call Value}
  {extra : Rule → Bool} {t : Token} {tr : Derivation}

private def namesBody (k : TokenKind) : Body .export_declaration (Option Node) :=
  .map (fun (_, n) => some n) (.seq (nextKind k) (.ref .export_clause))

private def starBody : Body .export_declaration (Option Node) :=
  .map (fun _ => none) (.seq (tok .star) (.negative (tok .kwAs)))

private theorem eval_namesBody (k : TokenKind) (hs : scan src p .normal ctx.mode = .ok t) :
    eval src (run (incremental extra) src d) ctx p (namesBody k) =
      if t.kind = k then bindReply (run grammar src d .export_clause ctx p)
        (fun n q => .hit (some n) q {}) else .fail .miss := by
  have same : run (incremental extra) src d .export_clause =
    run grammar src d .export_clause := incremental_available (r := .export_clause) rfl
  rw [namesBody, eval_map, eval_seq, nextKind, eval, eval, hs]
  by_cases hk : t.kind = k
  · simp [hk, bindReply_pure, bindReply_assoc, eval_ref, same]
  · simp [hk, bindReply]

private theorem eval_starBody (hs : scan src p .normal ctx.mode = .ok t) :
    eval src call ctx p starBody =
      if t.kind = .star then
        if (match scan src t.span.stop .normal ctx.mode with
          | .ok next => next.kind == .kwAs | .error _ => false) = true then .fail .miss
        else .hit none t.span.stop {tokens := [t]}
      else .fail .miss := by
  rw [starBody, eval, eval, eval_importToken (by decide), importToken, hs]
  by_cases hk : t.kind = .star
  case neg => simp only [ite_eq_right hk]
  simp only [ite_eq_left hk, eval_negative, eval_importToken (k := .kwAs) (by decide), importToken]
  cases scan src t.span.stop .normal ctx.mode with
  | error => rfl
  | ok next =>
    by_cases h : next.kind = .kwAs <;> simp [h, negativeReply, Derivation.append]

private def exportAttempt (src : Source) (ctx : Context) (pos start p d : Nat)
    (typed : Bool) (tr : Derivation) (call : Call Value)
    (label : String) (required : Bool) (form : Body .export_declaration (Option Node)) : Reply Node :=
  markReply .export_declaration label pos
    (prependReply tr (bindReply (eval src call (ctx.enter .exportBody) p form) fun names q =>
      sourceFrom src ctx start q d (.exporting typed names) required call))

private theorem eval_exportPart (label : Alternative .export_declaration)
    (clause : Body .export_declaration (Option Node)) (required : Bool)
    (active : enabled _ label ctx = true) :
    eval src (run (incremental extra) src d) ctx pos (exportPart label clause required) =
      markReply .export_declaration label.val pos
        (bindReply (importWord src ctx pos .kwExport) fun kw q =>
          bindReply (optReply q (importWord src (ctx.enter .exportBody) q .kwType))
            fun marker last =>
              bindReply (eval src (run (incremental extra) src d) (ctx.enter .exportBody)
                last clause) fun names next =>
                sourceFrom src ctx kw.span.start next d (.exporting marker.isSome names)
                  required (run (incremental extra) src d)) := by
  simp only [exportPart, eval_tag, ite_eq_left active, eval_importMap, eval_seq,
    eval_importWord (k := .kwExport) (by decide), eval_within, eval_opt,
    eval_importWord (k := .kwType) (by decide), eval_incremental_checkedStop,
    bindReply_assoc, bindReply_pure, ← eval_sourceFrom, moduleFinish]

private theorem attempts (typed : Bool) :
    let read := exportAttempt src ctx pos start p d typed tr (run (incremental extra) src d)
    choiceReply (read "named" false (namesBody .leftBrace))
      (choiceReply (read "namespace" true (namesBody .star)) (read "star" true starBody)) =
        reExportRoute src ctx pos d (run (incremental extra) src d) start p typed tr := by
  dsimp only [exportAttempt, reExportRoute]
  cases hs : scan src p .normal (ctx.enter .exportBody).mode with
  | error => simp [namesBody, nextKind, eval, hs, bindReply, prependReply, markReply, choiceReply]
  | ok item =>
    simp only [eval_namesBody _ hs, eval_starBody hs]
    by_cases hl : item.kind = .leftBrace
    · simp only [hl, reduceCtorEq, ↓reduceIte, reExportNames, Bool.false_eq_true]
      cases run grammar src d .export_clause (ctx.enter .exportBody) p with
      | fail why => cases why <;> rfl
      | hit =>
        simp only [import_bind_hit, module_prepend_hit, prependReply_append]
        exact marked_choice (sourceFrom_committed (.inr rfl)) _ _ _ _ _
    simp only [ite_eq_right hl]
    by_cases hk : item.kind = .star
    case neg => simp only [ite_eq_right hk]; rfl
    simp only [ite_eq_left hk, reExportNames, ↓reduceIte]
    cases run grammar src d .export_clause (ctx.enter .exportBody) p with
    | fail why =>
      cases why <;> try rfl
      simp only [reExportStar]
      by_cases accept : (match scan src item.span.stop .normal (ctx.enter .exportBody).mode with
          | .ok next => next.kind == .kwAs | .error _ => false) = true
      · simp only [ite_eq_left accept]; rfl
      · simp only [ite_eq_right accept, import_bind_hit, prependReply_append]; rfl
    | hit =>
      rw [show ∀ x : Reply Node, choiceReply
        (markReply .export_declaration "named" pos
          (prependReply tr (bindReply (.fail .miss : Reply (Option Node))
            (fun names q => sourceFrom src ctx start q d (.exporting typed names) false
              (run (incremental extra) src d))))) x = x by intros; rfl]
      simp only [import_bind_hit, module_prepend_hit, prependReply_append]
      exact marked_choice (sourceFrom_committed (.inr rfl)) _ _ _ _ _

theorem run_incremental_export_declaration (d : Nat) (on : extra .export_declaration = true) :
    run (incremental extra) src (d + 1) .export_declaration ctx pos =
      reExportReply src ctx pos d (run (incremental extra) src d) := by
  rw [run, incremental_step (body := exportDeclaration) on rfl]
  change eval src (run (incremental extra) src d) ctx pos exportDeclaration = _
  change eval _ _ _ _ (.choice (exportPart ⟨"named", by decide⟩ (namesBody .leftBrace) false)
    (.choice (exportPart ⟨"namespace", by decide⟩ (namesBody .star) true)
      (exportPart ⟨"star", by decide⟩ starBody true))) = _
  rw [eval_choice, eval_exportPart ⟨"named", by decide⟩ _ false rfl,
    eval_choice, eval_exportPart ⟨"namespace", by decide⟩ _ true rfl,
    eval_exportPart ⟨"star", by decide⟩ _ true rfl, reExportReply]
  cases importWord src ctx pos .kwExport with
  | fail why => cases why <;> rfl
  | hit kw q first =>
    simp only [import_bind_hit]
    rw [reExportPhase]
    cases importWord src (ctx.enter .exportBody) q .kwType with
    | fail why =>
      cases why <;> try rfl
      simp only [optReply, bindReply_pure]
      exact attempts false
    | hit =>
      simp only [optReply, import_bind_hit, prependReply_append]
      exact attempts true

end Spec.TypeScript.Full
