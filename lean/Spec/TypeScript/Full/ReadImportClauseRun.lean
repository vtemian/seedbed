import Spec.TypeScript.Full.ImportClauseRun
import Spec.TypeScript.Full.ReadModuleChoiceRun
import Spec.TypeScript.Full.ReadNamedEntryRun

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {ctx : Context} {pos d : Nat} {t : Token} {r : Rule} {call : Call Value}

def typePhaseAhead (src : Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok next =>
    if next.kind = .kwFrom then
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next.span.stop .normal with
      | .error _ => false
      | .ok after => after.kind == .kwFrom || after.kind == .equal
    else typeParameterName ctx next || next.kind == .star || next.kind == .leftBrace

def deferPhaseAhead (src : Input) (mode : Mode) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => true
  | .ok next =>
    if next.kind = .kwFrom then
      match Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes next.span.stop .normal with
      | .error _ => true
      | .ok after => after.kind != .stringLiteral
    else next.kind != .comma && next.kind != .equal

def selectImportPhase (src : Input) (ctx : Context) (first : Token) : ImportPhase :=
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

private theorem eval_phaseWord (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (.guard (fun _ x => x.kind != .kwFrom) referenceToken) =
      if typeParameterName ctx t && t.kind != .kwFrom then .hit t t.span.stop {tokens := [t]}
      else .fail .miss := by
  rw [Doc.eval, referenceToken, Doc.eval, Doc.eval, hs]
  by_cases h : NameRole.ordinary.accepts t.kind = true
  · cases hp : ctx.permitsReference t.kind <;>
      simp [typeParameterName, h, NameRole.accepts_ne_eof h, jsxEscape, hp]
  · simp [typeParameterName, h]

private theorem eval_typeLead :
    Doc.eval src.entry src.bytes call ctx pos (.look (typeLead (r := r))) =
      if typePhaseAhead src ctx pos then .hit () pos {} else .fail .miss := by
  rw [Doc.eval_look, typePhaseAhead]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [typeLead, referenceToken, Doc.eval, hs, lookReply, Failure.speculate]
  | ok next =>
    dsimp only [typeLead]
    rw [Doc.eval_choice, Doc.eval_choice, eval_phaseWord (src := src) hs]
    simp only [tok, Doc.eval, hs]
    by_cases hf : next.kind = .kwFrom
    · simp [hf, choiceReply]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next.span.stop .normal with
      | error => rfl
      | ok after =>
        by_cases h : after.kind = .kwFrom
        · simp [h, lookReply]
        · by_cases he : after.kind = .equal <;> simp [h, he, lookReply, Failure.speculate]
    · by_cases hw : typeParameterName ctx next = true
      · simp [hf, hw, choiceReply, lookReply]
      · by_cases hs : next.kind = .star
        · simp [hw, hs, choiceReply, lookReply]
        · by_cases hb : next.kind = .leftBrace <;>
            simp [hf, hw, hs, hb, choiceReply, lookReply, Failure.speculate]

private theorem eval_deferException :
    Doc.eval src.entry src.bytes call ctx pos (.negative (deferException (r := r))) =
      if deferPhaseAhead src ctx.mode pos then .hit () pos {} else .fail .miss := by
  rw [Doc.eval_negative, deferPhaseAhead]
  simp only [deferException, tok, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok next =>
    by_cases hf : next.kind = .kwFrom
    · simp [hf]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next.span.stop .normal with
      | error => rfl
      | ok after => by_cases h : after.kind = .stringLiteral <;> simp [h, negativeReply]
    · by_cases hc : next.kind = .comma
      · simp [hc, negativeReply]
      · by_cases he : next.kind = .equal <;> simp [hf, hc, he, negativeReply]

private theorem eval_importTypePhase (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (importTypePhase (r := r)) =
      if t.kind = .kwType then
        if typePhaseAhead src ctx t.span.stop then .hit t t.span.stop {tokens := [t]}
        else .fail .miss
      else .fail .miss := by
  change Doc.eval src.entry src.bytes call ctx pos (.map Prod.fst
    (.seq (tok .kwType) (.look (typeLead (r := r))))) = _
  rw [Doc.eval, Doc.eval, tok, Doc.eval, hs]
  by_cases hk : t.kind = .kwType
  · have he : t.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk, eval_typeLead (src := src)]
    cases typePhaseAhead src ctx t.span.stop <;> rfl
  · simp [hk]

private theorem eval_deferPhase (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (deferPhase (r := r)) =
      if t.kind = .kwDefer then
        if deferPhaseAhead src ctx.mode t.span.stop then .hit t t.span.stop {tokens := [t]}
        else .fail .miss
      else .fail .miss := by
  change Doc.eval src.entry src.bytes call ctx pos (.map Prod.fst
    (.seq (tok .kwDefer) (.negative (deferException (r := r))))) = _
  rw [Doc.eval, Doc.eval, tok, Doc.eval, hs]
  by_cases hk : t.kind = .kwDefer
  · have he : t.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk, eval_deferException (src := src)]
    cases deferPhaseAhead src ctx.mode t.span.stop <;> rfl
  · simp [hk]

theorem eval_importPhase (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) (phase : ImportPhase) :
    Doc.eval src.entry src.bytes call ctx pos (importPhase (r := r) phase) =
      if phase = selectImportPhase src ctx t then
        if phase = .ordinary then .hit () pos {} else .hit () t.span.stop {tokens := [t]}
      else .fail .miss := by
  cases phase
  case' ordinary => rw [importPhase, Doc.eval_negative, Doc.eval_choice, eval_importTypePhase (src := src) hs, eval_deferPhase (src := src) hs]
  case' typeOnly => rw [importPhase, Doc.eval, eval_importTypePhase (src := src) hs]
  case' deferred => rw [importPhase, Doc.eval, eval_deferPhase (src := src) hs]
  all_goals
    by_cases ht : t.kind = .kwType
    · cases h : typePhaseAhead src ctx t.span.stop <;>
        simp [selectImportPhase, ht, h, choiceReply, negativeReply]
    · by_cases hd : t.kind = .kwDefer
      · cases h : deferPhaseAhead src ctx.mode t.span.stop <;>
          simp [selectImportPhase, hd, h, choiceReply, negativeReply]
      · simp [selectImportPhase, ht, hd, choiceReply, negativeReply]

def importTailReply (src : Input) (ctx : Context) (pos d : Nat) : Reply (Option Node) :=
  match namedCommaReply src ctx pos with
  | .fail .miss => .hit none pos {}
  | .fail reason => .fail reason
  | .hit q _ first =>
    match cutReply q (Read.run grammar src d .named_bindings ctx q) with
    | .fail reason => .fail reason
    | .hit names stop rest => .hit (some names) stop (first.append rest)

theorem importTailReply_committed : importTailReply src ctx pos d ≠ .fail .miss := by
  unfold importTailReply
  cases namedCommaReply src ctx pos with
  | fail reason => cases reason <;> simp
  | hit q _ first =>
    dsimp only
    cases Read.run grammar src d .named_bindings ctx q with
    | fail reason => cases reason <;> simp [cutReply]
    | hit => simp [cutReply]

private theorem eval_importTail :
    Doc.eval (owner := .import_clause) src.entry src.bytes (Read.run grammar src d) ctx pos
      (opt (.map Prod.snd (.seq (tok .comma) (.cut (.ref .named_bindings))))) =
      importTailReply src ctx pos d := by
  rw [Doc.eval_opt, Doc.eval, Doc.eval, eval_namedCommaToken (src := src), importTailReply, namedCommaReply]
  cases namedCommaToken src ctx pos with
  | fail reason => cases reason <;> rfl
  | hit comma q first =>
    simp only [Doc.eval_cut, Doc.eval_ref]
    cases Read.run grammar src d .named_bindings ctx q with
    | fail reason => cases reason <;> rfl
    | hit => rfl

def importBindingsReply (src : Input) (ctx : Context) (pos d : Nat) :
    Reply (Option Node × Option Node) :=
  match Read.run grammar src d .identifier_reference ctx pos with
  | .fail .miss =>
    match Read.run grammar src d .named_bindings ctx pos with
    | .fail reason => .fail reason
    | .hit names stop tr => .hit (none, some names) stop tr
  | .fail reason => .fail reason
  | .hit name next first =>
    match importTailReply src ctx next d with
    | .fail reason => .fail reason
    | .hit names stop rest => .hit (some name, names) stop (first.append rest)

theorem eval_importBindings :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos importBindings = importBindingsReply src ctx pos d := by
  dsimp only [importBindings]
  rw [Doc.eval_choice, Doc.eval, Doc.eval, Doc.eval_ref, importBindingsReply]
  cases Read.run grammar src d .identifier_reference ctx pos with
  | fail reason =>
    cases reason
    case miss =>
      simp only [choiceReply, Doc.eval]
      cases Read.run grammar src d .named_bindings ctx pos <;> rfl
    all_goals rfl
  | hit name next first =>
    dsimp only
    rw [eval_importTail (src := src)]
    cases ht : importTailReply src ctx next d with
    | fail reason =>
      cases reason
      case miss => exact False.elim (importTailReply_committed ht)
      all_goals rfl
    | hit => rfl

def importClauseBody (src : Input) (ctx : Context) (pos d : Nat) (first : Token)
    (phase : ImportPhase) : Reply Node :=
  if phase = .ordinary then
    importClauseFinish ctx first.span.start phase (importBindingsReply src ctx pos d)
  else
    prependReply {tokens := [first]}
      (importClauseFinish ctx first.span.start phase (importBindingsReply src ctx first.span.stop d))

def importClauseReply (src : Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok first =>
    let phase := selectImportPhase src ctx first
    markReply .import_clause phase.label pos (importClauseBody src ctx pos d first phase)

private theorem eval_clausePart (label : Alternative .import_clause) (phase : ImportPhase)
    (active : enabled .import_clause label ctx = true) :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos (clausePart label phase) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok first =>
        if phase = selectImportPhase src ctx first then
          markReply .import_clause label.val pos (importClauseBody src ctx pos d first phase)
        else .fail .miss := by
  rw [clausePart, Doc.eval_tag, ite_eq_left active, Doc.eval_mapWithContext, Doc.eval, Doc.eval]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok first =>
    dsimp only
    rw [Doc.eval, eval_importPhase (src := src) hs phase]
    by_cases h : phase = selectImportPhase src ctx first
    · simp only [ite_eq_left h, importClauseBody]
      by_cases ho : phase = .ordinary
      · simp only [ite_eq_left ho]
        rw [Doc.eval, eval_importBindings (src := src)]
        cases importBindingsReply src ctx pos d with
        | fail => rfl
        | hit pair =>
          rcases pair with ⟨name, names⟩
          simp [Doc.eval_here, importClauseFinish, Derivation.append]
      · simp only [ite_eq_right ho]
        rw [Doc.eval, eval_importBindings (src := src)]
        cases importBindingsReply src ctx first.span.stop d with
        | fail => rfl
        | hit pair =>
          rcases pair with ⟨name, names⟩
          simp [Doc.eval_here, importClauseFinish, prependReply, Derivation.append]
    · simp only [ite_eq_right h]; rfl

private theorem clauseFallback (x : Reply Node) : choiceReply x (.fail .miss) = x := by
  cases x with
  | fail reason => cases reason <;> rfl
  | hit => rfl

private theorem clauseMiss (x : Reply Node) : choiceReply (.fail .miss) x = x := rfl

theorem run_import_clause (d : Nat) :
    Read.run grammar src (d + 1) .import_clause ctx pos = importClauseReply src ctx pos d := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos importClause = _
  rw [importClause, Doc.eval_choice, eval_clausePart (src := src) ⟨"type", by decide⟩ .typeOnly rfl,
    Doc.eval_choice, eval_clausePart (src := src) ⟨"defer", by decide⟩ .deferred rfl,
    eval_clausePart (src := src) ⟨"ordinary", by decide⟩ .ordinary rfl, importClauseReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok first =>
    dsimp only
    cases selectImportPhase src ctx first <;> simp [clauseFallback, clauseMiss, ImportPhase.label]

end Spec.TypeScript.Full.Read
