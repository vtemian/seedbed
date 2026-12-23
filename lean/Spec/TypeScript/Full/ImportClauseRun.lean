import Spec.TypeScript.Full.ModuleChoiceRun
import Spec.TypeScript.Full.NamedEntryRun
import Spec.TypeScript.EvalScope

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos d : Nat} {t : Token} {r : Rule} {call : Call Value}

def typePhaseAhead (src : Source) (ctx : Context) (pos : Nat) : Bool :=
  match scan src pos .normal ctx.mode with
  | .error _ => false
  | .ok next =>
    if next.kind = .kwFrom then
      match scan src next.span.stop .normal ctx.mode with
      | .error _ => false
      | .ok after => after.kind == .kwFrom || after.kind == .equal
    else typeParameterName ctx next || next.kind == .star || next.kind == .leftBrace

def deferPhaseAhead (src : Source) (mode : Mode) (pos : Nat) : Bool :=
  match scan src pos .normal mode with
  | .error _ => true
  | .ok next =>
    if next.kind = .kwFrom then
      match scan src next.span.stop .normal mode with
      | .error _ => true
      | .ok after => after.kind != .stringLiteral
    else next.kind != .comma && next.kind != .equal

def selectImportPhase (src : Source) (ctx : Context) (first : Token) : ImportPhase :=
  if first.kind = .kwType then
    if typePhaseAhead src ctx first.span.stop then .typeOnly else .ordinary
  else if first.kind = .kwDefer then
    if deferPhaseAhead src ctx.mode first.span.stop then .deferred else .ordinary
  else .ordinary

private def typeLead {r : Rule} : Body r Token :=
  let word : Body r Token := .guard (fun _ t => t.kind != .kwFrom) referenceToken
  let fromName : Body r Token := .map Prod.fst
    (.seq (tok .kwFrom) (.choice (tok .kwFrom) (tok .equal)))
  .choice (.choice word fromName) (.choice (tok .star) (tok .leftBrace))

private def deferException {r : Rule} : Body r Token :=
  .choice (tok .comma)
    (.choice (tok .equal) (.map Prod.fst (.seq (tok .kwFrom) (tok .stringLiteral))))

private theorem eval_phaseWord (hs : scan src pos .normal ctx.mode = .ok t) :
    eval (owner := r) src call ctx pos (.guard (fun _ x => x.kind != .kwFrom) referenceToken) =
      if typeParameterName ctx t && t.kind != .kwFrom then .hit t t.span.stop {tokens := [t]}
      else .fail .miss := by
  rw [eval, referenceToken, eval, eval, hs]
  by_cases h : NameRole.ordinary.accepts t.kind = true
  · cases hp : ctx.permitsReference t.kind <;>
      simp [typeParameterName, h, NameRole.accepts_ne_eof h, jsxEscape, hp]
  · simp [typeParameterName, h]

private theorem eval_typeLead :
    eval src call ctx pos (.look (typeLead (r := r))) =
      if typePhaseAhead src ctx pos then .hit () pos {} else .fail .miss := by
  rw [eval_look, typePhaseAhead]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [typeLead, referenceToken, eval, hs, lookReply, Failure.speculate]
  | ok next =>
    dsimp only [typeLead]
    rw [eval_choice, eval_choice, eval_phaseWord hs]
    simp only [tok, eval, hs]
    by_cases hf : next.kind = .kwFrom
    · simp [hf, choiceReply]
      cases scan src next.span.stop .normal ctx.mode with
      | error => rfl
      | ok after =>
        by_cases h : after.kind = .kwFrom
        · simp [h, lookReply, choiceReply]
        · by_cases he : after.kind = .equal <;> simp [h, he, lookReply, choiceReply, Failure.speculate]
    · by_cases hw : typeParameterName ctx next = true
      · simp [hf, hw, choiceReply, lookReply]
      · by_cases hs : next.kind = .star
        · simp [hw, hs, choiceReply, lookReply]
        · by_cases hb : next.kind = .leftBrace <;>
            simp [hf, hw, hs, hb, choiceReply, lookReply, Failure.speculate]

private theorem eval_deferException :
    eval src call ctx pos (.negative (deferException (r := r))) =
      if deferPhaseAhead src ctx.mode pos then .hit () pos {} else .fail .miss := by
  rw [eval_negative, deferPhaseAhead]
  simp only [deferException, tok, eval]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok next =>
    by_cases hf : next.kind = .kwFrom
    · simp [hf]
      cases scan src next.span.stop .normal ctx.mode with
      | error => rfl
      | ok after => by_cases h : after.kind = .stringLiteral <;> simp [h, negativeReply]
    · by_cases hc : next.kind = .comma
      · simp [hc, negativeReply]
      · by_cases he : next.kind = .equal <;> simp [hf, hc, he, negativeReply]

private theorem eval_importTypePhase (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (importTypePhase (r := r)) =
      if t.kind = .kwType then
        if typePhaseAhead src ctx t.span.stop then .hit t t.span.stop {tokens := [t]}
        else .fail .miss
      else .fail .miss := by
  change eval src call ctx pos (.map Prod.fst
    (.seq (tok .kwType) (.look (typeLead (r := r))))) = _
  rw [eval, eval, tok, eval, hs]
  by_cases hk : t.kind = .kwType
  · have he : t.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk, eval_typeLead]
    cases typePhaseAhead src ctx t.span.stop <;> rfl
  · simp [hk]

private theorem eval_deferPhase (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (deferPhase (r := r)) =
      if t.kind = .kwDefer then
        if deferPhaseAhead src ctx.mode t.span.stop then .hit t t.span.stop {tokens := [t]}
        else .fail .miss
      else .fail .miss := by
  change eval src call ctx pos (.map Prod.fst
    (.seq (tok .kwDefer) (.negative (deferException (r := r))))) = _
  rw [eval, eval, tok, eval, hs]
  by_cases hk : t.kind = .kwDefer
  · have he : t.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk, eval_deferException]
    cases deferPhaseAhead src ctx.mode t.span.stop <;> rfl
  · simp [hk]

theorem eval_importPhase (hs : scan src pos .normal ctx.mode = .ok t) (phase : ImportPhase) :
    eval src call ctx pos (importPhase (r := r) phase) =
      if phase = selectImportPhase src ctx t then
        if phase = .ordinary then .hit () pos {} else .hit () t.span.stop {tokens := [t]}
      else .fail .miss := by
  cases phase
  case' ordinary => rw [importPhase, eval_negative, eval_choice, eval_importTypePhase hs, eval_deferPhase hs]
  case' typeOnly => rw [importPhase, eval, eval_importTypePhase hs]
  case' deferred => rw [importPhase, eval, eval_deferPhase hs]
  all_goals
    by_cases ht : t.kind = .kwType
    · cases h : typePhaseAhead src ctx t.span.stop <;>
        simp [selectImportPhase, ht, h, choiceReply, negativeReply]
    · by_cases hd : t.kind = .kwDefer
      · cases h : deferPhaseAhead src ctx.mode t.span.stop <;>
          simp [selectImportPhase, ht, hd, h, choiceReply, negativeReply]
      · simp [selectImportPhase, ht, hd, choiceReply, negativeReply]

def importTailReply (src : Source) (ctx : Context) (pos d : Nat) : Reply (Option Node) :=
  match namedCommaReply src ctx pos with
  | .fail .miss => .hit none pos {}
  | .fail reason => .fail reason
  | .hit q _ first =>
    match cutReply q (run grammar src d .named_bindings ctx q) with
    | .fail reason => .fail reason
    | .hit names stop rest => .hit (some names) stop (first.append rest)

theorem importTailReply_committed : importTailReply src ctx pos d ≠ .fail .miss := by
  unfold importTailReply
  cases namedCommaReply src ctx pos with
  | fail reason => cases reason <;> simp
  | hit q _ first =>
    cases run grammar src d .named_bindings ctx q with
    | fail reason => cases reason <;> simp [cutReply]
    | hit => simp [cutReply]

private theorem eval_importTail :
    eval (owner := .import_clause) src (run grammar src d) ctx pos
      (opt (.map Prod.snd (.seq (tok .comma) (.cut (.ref .named_bindings))))) =
      importTailReply src ctx pos d := by
  rw [eval_opt, eval, eval, eval_namedCommaToken, importTailReply, namedCommaReply]
  cases namedCommaToken src ctx pos with
  | fail reason => cases reason <;> rfl
  | hit comma q first =>
    simp only [eval_cut, eval_ref]
    cases run grammar src d .named_bindings ctx q with
    | fail reason => cases reason <;> rfl
    | hit => rfl

def importBindingsReply (src : Source) (ctx : Context) (pos d : Nat) :
    Reply (Option Node × Option Node) :=
  match run grammar src d .identifier_reference ctx pos with
  | .fail .miss =>
    match run grammar src d .named_bindings ctx pos with
    | .fail reason => .fail reason
    | .hit names stop tr => .hit (none, some names) stop tr
  | .fail reason => .fail reason
  | .hit name next first =>
    match importTailReply src ctx next d with
    | .fail reason => .fail reason
    | .hit names stop rest => .hit (some name, names) stop (first.append rest)

theorem eval_importBindings :
    eval src (run grammar src d) ctx pos importBindings = importBindingsReply src ctx pos d := by
  dsimp only [importBindings]
  rw [eval_choice, eval, eval, eval_ref, importBindingsReply]
  cases run grammar src d .identifier_reference ctx pos with
  | fail reason =>
    cases reason
    case miss =>
      simp only [choiceReply, eval, eval_ref]
      cases run grammar src d .named_bindings ctx pos <;> rfl
    all_goals rfl
  | hit name next first =>
    simp only [eval_importTail]
    cases ht : importTailReply src ctx next d with
    | fail reason =>
      cases reason
      case miss => exact False.elim (importTailReply_committed ht)
      all_goals rfl
    | hit => rfl

def ImportPhase.label : ImportPhase → String
  | .ordinary => "ordinary"
  | .typeOnly => "type"
  | .deferred => "defer"

def importClauseFinish (ctx : Context) (start : Nat) (phase : ImportPhase) :
    Reply (Option Node × Option Node) → Reply Node
  | .fail reason => .fail reason
  | .hit (name, names) stop tr =>
    .hit (Node.importClause ctx ⟨start, stop⟩ phase name names) stop tr

def importClauseBody (src : Source) (ctx : Context) (pos d : Nat) (first : Token)
    (phase : ImportPhase) : Reply Node :=
  if phase = .ordinary then
    importClauseFinish ctx first.span.start phase (importBindingsReply src ctx pos d)
  else
    prependReply {tokens := [first]}
      (importClauseFinish ctx first.span.start phase (importBindingsReply src ctx first.span.stop d))

def importClauseReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok first =>
    let phase := selectImportPhase src ctx first
    markReply .import_clause phase.label pos (importClauseBody src ctx pos d first phase)

private theorem eval_clausePart (label : Alternative .import_clause) (phase : ImportPhase)
    (active : enabled .import_clause label ctx = true) :
    eval src (run grammar src d) ctx pos (clausePart label phase) =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok first =>
        if phase = selectImportPhase src ctx first then
          markReply .import_clause label.val pos (importClauseBody src ctx pos d first phase)
        else .fail .miss := by
  rw [clausePart, eval_tag, ite_eq_left active, eval_mapWithContext, eval, eval]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok first =>
    dsimp only
    rw [eval, eval_importPhase hs phase]
    by_cases h : phase = selectImportPhase src ctx first
    · simp only [ite_eq_left h, importClauseBody]
      by_cases ho : phase = .ordinary
      · simp only [ite_eq_left ho]
        rw [eval, eval_importBindings]
        cases importBindingsReply src ctx pos d with
        | fail => rfl
        | hit pair =>
          rcases pair with ⟨name, names⟩
          simp [eval_here, importClauseFinish, Derivation.append]
      · simp only [ite_eq_right ho]
        rw [eval, eval_importBindings]
        cases importBindingsReply src ctx first.span.stop d with
        | fail => rfl
        | hit pair =>
          rcases pair with ⟨name, names⟩
          simp [eval_here, importClauseFinish, prependReply, Derivation.append]
    · simp only [ite_eq_right h]; rfl

private theorem clauseFallback (x : Reply Node) : choiceReply x (.fail .miss) = x := by
  cases x with
  | fail reason => cases reason <;> rfl
  | hit => rfl

private theorem clauseMiss (x : Reply Node) : choiceReply (.fail .miss) x = x := rfl

theorem run_import_clause (d : Nat) :
    run grammar src (d + 1) .import_clause ctx pos = importClauseReply src ctx pos d := by
  change eval src (run grammar src d) ctx pos importClause = _
  rw [importClause, eval_choice, eval_clausePart ⟨"type", by decide⟩ .typeOnly rfl,
    eval_choice, eval_clausePart ⟨"defer", by decide⟩ .deferred rfl,
    eval_clausePart ⟨"ordinary", by decide⟩ .ordinary rfl, importClauseReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok first =>
    dsimp only
    cases selectImportPhase src ctx first <;> simp [clauseFallback, clauseMiss, ImportPhase.label]

end Spec.TypeScript.Full
