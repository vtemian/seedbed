import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ModuleExportSource
import Spec.TypeScript.Full.ModuleImportRun

namespace Spec.TypeScript.Full

open Initial

def reExportStar (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (start : Nat) (typed : Bool) (tr : Derivation) (star : Token) : Reply Node :=
  let c := ctx.enter .exportBody
  let next := Doc.Reader.scan ⟨c.mode, src.entry⟩ src.bytes star.span.stop .normal
  if (match next with | .ok t => t.kind == .kwAs | .error _ => false) = true then .fail .miss
  else markReply .export_declaration "star" pos
    (prependReply (tr.append {tokens := [star]})
      (sourceFrom src ctx start star.span.stop d (.exporting typed none) true call))

def reExportNames (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (start p : Nat) (typed : Bool) (tr : Derivation) (t : Token) (star : Bool) : Reply Node :=
  match Read.run grammar src d .export_clause (ctx.enter .exportBody) p with
  | .fail .miss =>
    if star then reExportStar src ctx pos d call start typed tr t else .fail .miss
  | .fail why => .fail why
  | .hit clause q inner =>
    markReply .export_declaration (if star then "namespace" else "named") pos
      (prependReply (tr.append inner)
        (sourceFrom src ctx start q d (.exporting typed (some clause)) star call))

def reExportRoute (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (start p : Nat) (typed : Bool) (tr : Derivation) : Reply Node :=
  match Doc.Reader.scan ⟨(ctx.enter .exportBody).mode, src.entry⟩ src.bytes p .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftBrace then reExportNames src ctx pos d call start p typed tr t false
    else if t.kind = .star then reExportNames src ctx pos d call start p typed tr t true
    else .fail .miss

def reExportPhase (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value)
    (start p : Nat) (tr : Derivation) : Reply Node :=
  match importWord src (ctx.enter .exportBody) p .kwType with
  | .fail .miss => reExportRoute src ctx pos d call start p false tr
  | .fail why => .fail why
  | .hit _ q marker => reExportRoute src ctx pos d call start q true (tr.append marker)

def reExportReply (src : Read.Input) (ctx : Context) (pos d : Nat) (call : Call Value) : Reply Node :=
  match importWord src ctx pos .kwExport with
  | .fail why => .fail why
  | .hit kw p tr => reExportPhase src ctx pos d call kw.span.start p tr

variable {src : Read.Input} {ctx : Context} {pos start p d : Nat} {call : Call Value}
  {extra : Rule → Bool} {t : Token} {tr : Derivation}

private def namesBody (k : TokenKind) : Body .export_declaration (Option Node) :=
  .map (fun (_, n) => some n) (.seq (nextKind k) (.ref .export_clause))

private def starBody : Body .export_declaration (Option Node) :=
  .map (fun _ => none) (.seq (tok .star) (.negative (tok .kwAs)))

private theorem eval_namesBody (k : TokenKind) (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal = .ok t) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx p (namesBody k) =
      if t.kind = k then bindReply (Read.run grammar src d .export_clause ctx p)
        (fun n q => .hit (some n) q {}) else .fail .miss := by
  have same : Read.run (incremental extra) src d .export_clause =
    Read.run grammar src d .export_clause := Read.incremental_available (r := .export_clause) rfl
  rw [namesBody, Doc.eval_map, Doc.eval_seq, nextKind, Doc.eval, Doc.eval, hs]
  by_cases hk : t.kind = k
  · simp [hk, bindReply_pure, bindReply_assoc, Doc.eval_ref, same]
  · simp [hk, bindReply]

private theorem eval_starBody (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx p starBody =
      if t.kind = .star then
        if (match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
          | .ok next => next.kind == .kwAs | .error _ => false) = true then .fail .miss
        else .hit none t.span.stop {tokens := [t]}
      else .fail .miss := by
  rw [starBody, Doc.eval, Doc.eval, eval_importToken (src := src) (by decide), importToken, hs]
  by_cases hk : t.kind = .star
  case neg => simp only [ite_eq_right hk]
  simp only [ite_eq_left hk, Doc.eval_negative, eval_importToken (src := src) (k := .kwAs) (by decide), importToken]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
  | error => rfl
  | ok next =>
    by_cases h : next.kind = .kwAs <;> simp [h, negativeReply, Derivation.append]

private def exportAttempt (src : Read.Input) (ctx : Context) (pos start p d : Nat)
    (typed : Bool) (tr : Derivation) (call : Call Value)
    (label : String) (required : Bool) (form : Body .export_declaration (Option Node)) : Reply Node :=
  markReply .export_declaration label pos
    (prependReply tr (bindReply (Doc.eval src.entry src.bytes call (ctx.enter .exportBody) p form) fun names q =>
      sourceFrom src ctx start q d (.exporting typed names) required call))

private theorem eval_exportPart (label : Alternative .export_declaration)
    (clause : Body .export_declaration (Option Node)) (required : Bool)
    (active : enabled _ label ctx = true) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (exportPart label clause required) =
      markReply .export_declaration label.val pos
        (bindReply (importWord src ctx pos .kwExport) fun kw q =>
          bindReply (optReply q (importWord src (ctx.enter .exportBody) q .kwType))
            fun marker last =>
              bindReply (Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) (ctx.enter .exportBody)
                last clause) fun names next =>
                sourceFrom src ctx kw.span.start next d (.exporting marker.isSome names)
                  required (Read.run (incremental extra) src d)) := by
  simp only [exportPart, Doc.eval_tag, ite_eq_left active, Doc.eval_importMap, Doc.eval_seq,
    eval_importWord (src := src) (k := .kwExport) (by decide), Doc.eval_within, Doc.eval_opt,
    eval_importWord (src := src) (k := .kwType) (by decide), eval_incremental_checkedStop (src := src),
    bindReply_assoc, bindReply_pure, ← eval_sourceFrom (src := src), moduleFinish]

private theorem attempts (typed : Bool) :
    let read := exportAttempt src ctx pos start p d typed tr (Read.run (incremental extra) src d)
    choiceReply (read "named" false (namesBody .leftBrace))
      (choiceReply (read "namespace" true (namesBody .star)) (read "star" true starBody)) =
        reExportRoute src ctx pos d (Read.run (incremental extra) src d) start p typed tr := by
  dsimp only [exportAttempt, reExportRoute]
  cases hs : Doc.Reader.scan ⟨(ctx.enter .exportBody).mode, src.entry⟩ src.bytes p .normal with
  | error => simp [namesBody, nextKind, Doc.eval, hs, bindReply, prependReply, markReply, choiceReply]
  | ok item =>
    simp only [eval_namesBody (src := src) _ hs, eval_starBody (src := src) hs]
    by_cases hl : item.kind = .leftBrace
    · simp only [hl, reduceCtorEq, ↓reduceIte, reExportNames, Bool.false_eq_true]
      cases Read.run grammar src d .export_clause (ctx.enter .exportBody) p with
      | fail why => cases why <;> rfl
      | hit =>
        simp only [import_bind_hit, module_prepend_hit, prependReply_append]
        exact marked_choice (sourceFrom_committed (.inr rfl)) _ _ _ _ _
    simp only [ite_eq_right hl]
    by_cases hk : item.kind = .star
    case neg => simp only [ite_eq_right hk]; rfl
    simp only [ite_eq_left hk, reExportNames, ↓reduceIte]
    cases Read.run grammar src d .export_clause (ctx.enter .exportBody) p with
    | fail why =>
      cases why <;> try rfl
      simp only [reExportStar]
      by_cases accept : (match Doc.Reader.scan ⟨(ctx.enter .exportBody).mode, src.entry⟩ src.bytes item.span.stop .normal with
          | .ok next => next.kind == .kwAs | .error _ => false) = true
      · simp only [ite_eq_left accept]; rfl
      · simp only [ite_eq_right accept, import_bind_hit, prependReply_append]; rfl
    | hit =>
      rw [show ∀ x : Reply Node, choiceReply
        (markReply .export_declaration "named" pos
          (prependReply tr (bindReply (.fail .miss : Reply (Option Node))
            (fun names q => sourceFrom src ctx start q d (.exporting typed names) false
              (Read.run (incremental extra) src d))))) x = x by intros; rfl]
      simp only [import_bind_hit, module_prepend_hit, prependReply_append]
      exact marked_choice (sourceFrom_committed (.inr rfl)) _ _ _ _ _

theorem run_incremental_export_declaration (d : Nat) (on : extra .export_declaration = true) :
    Read.run (incremental extra) src (d + 1) .export_declaration ctx pos =
      reExportReply src ctx pos d (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := exportDeclaration) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos exportDeclaration = _
  change Doc.eval _ _ _ _ _ (.choice (exportPart ⟨"named", by decide⟩ (namesBody .leftBrace) false)
    (.choice (exportPart ⟨"namespace", by decide⟩ (namesBody .star) true)
      (exportPart ⟨"star", by decide⟩ starBody true))) = _
  rw [Doc.eval_choice, eval_exportPart (src := src) ⟨"named", by decide⟩ _ false rfl,
    Doc.eval_choice, eval_exportPart (src := src) ⟨"namespace", by decide⟩ _ true rfl,
    eval_exportPart (src := src) ⟨"star", by decide⟩ _ true rfl, reExportReply]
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
