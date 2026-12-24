import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.VariableListRun

namespace Spec.TypeScript.Full

open Initial

def DeclarationKind.keyword : DeclarationKind → TokenKind
  | .var => .kwVar
  | .letBinding => .kwLet
  | .const => .kwConst
  | .usingResource => .kwUsing
  | .awaitUsing => .kwAwait

def DeclarationKind.description : DeclarationKind → String
  | .var => "var"
  | .letBinding => "let"
  | .const => "const"
  | .usingResource => "using"
  | .awaitUsing => "await_using"

def DeclarationKind.lead {r : Rule} : DeclarationKind → Body r Token
  | .var => tok .kwVar
  | .letBinding => letLead
  | .const => constLead
  | .usingResource => resourceLead false
  | .awaitUsing => awaitUsingLead

def variableKeyword (k : TokenKind) : Option DeclarationKind :=
  if k = .kwVar then some .var
  else if k = .kwLet then some .letBinding
  else if k = .kwConst then some .const
  else if k = .kwUsing then some .usingResource
  else if k = .kwAwait then some .awaitUsing
  else none

def resourceAhead (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t => !t.precedingLineBreak && (NameRole.ordinary.accepts t.kind || t.kind == .leftBrace)

def variableAllowed (src : Read.Input) (ctx : Context) (pos : Nat) : DeclarationKind → Bool
  | .var => true
  | .letBinding =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error _ => false
    | .ok t => NameRole.ordinary.accepts t.kind || t.kind == .leftBrace || t.kind == .leftBracket
  | .const =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error _ => true
    | .ok t => t.kind != .kwEnum
  | .usingResource => resourceAhead src ctx pos
  | .awaitUsing =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error _ => false
    | .ok t => if t.kind = .kwUsing then resourceAhead src ctx t.span.stop else false

def variableAhead (src : Read.Input) (ctx : Context) (pos : Nat) : Option DeclarationKind :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => none
  | .ok t =>
    match variableKeyword t.kind with
    | some kind => if variableAllowed src ctx t.span.stop kind then some kind else none
    | none => none

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {r : Rule}

private theorem variableKeyword_eq (k : TokenKind) (kind : DeclarationKind) :
    variableKeyword k = some kind ↔ k = kind.keyword := by
  constructor
  · intro eq
    unfold variableKeyword at eq
    split at eq
    next h => cases eq; exact h
    split at eq
    next h => cases eq; exact h
    split at eq
    next h => cases eq; exact h
    split at eq
    next h => cases eq; exact h
    split at eq
    next h => cases eq; exact h
    contradiction
  · rintro rfl
    cases kind <;> rfl

def variableMatches (src : Read.Input) (ctx : Context) (pos : Nat)
    (kind : DeclarationKind) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t => if t.kind = kind.keyword then variableAllowed src ctx t.span.stop kind else false

theorem variableAhead_eq (kind : DeclarationKind) :
    variableAhead src ctx pos = some kind ↔ variableMatches src ctx pos kind = true := by
  rw [variableAhead, variableMatches]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp
  | ok t =>
    simp only
    have eq := variableKeyword_eq t.kind kind
    by_cases hw : t.kind = kind.keyword
    · rw [eq.mpr hw, ite_eq_left hw]
      simp
    rw [ite_eq_right hw]
    cases h : variableKeyword t.kind with
    | none => simp
    | some selected =>
      have ne : selected ≠ kind := fun e => hw (eq.mp (h.trans (congrArg some e)))
      simp [ne]

private theorem scan_cases (src : Read.Input) (ctx : Context) (p : Nat) :
    (∃ e, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal = .error e) ∨ (∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal = .ok t) := by
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal with
  | error => exact .inl ⟨_, rfl⟩
  | ok => exact .inr ⟨_, rfl⟩

private theorem eval_resourceAhead (q : Nat) :
    lookReply pos (Doc.eval (owner := r) src.entry src.bytes call ctx q (resourceLead false)) =
      if variableAllowed src ctx q .awaitUsing then .hit () pos {} else .fail .miss := by
  simp only [resourceLead, Bool.false_eq_true, ↓reduceIte, Doc.eval_map, Doc.eval_seq, eval_importToken (src := src) (k := .kwUsing)
    (by decide), importToken, variableAllowed, Bool.false_and, Bool.not_false, Bool.and_true]
  rcases scan_cases src ctx q with ⟨_, hs⟩ | ⟨t, hs⟩ <;> simp only [hs]
  · rfl
  · by_cases usingWord : t.kind = .kwUsing
    · simp only [ite_eq_left usingWord, bindReply, resourceAhead, Doc.eval]
      rcases scan_cases src ctx t.span.stop with ⟨_, hn⟩ | ⟨next, hn⟩ <;> simp only [hn]
      · rfl
      rcases Bool.eq_false_or_eq_true (!next.precedingLineBreak &&
        (NameRole.ordinary.accepts next.kind || next.kind == .leftBrace)) with h | h <;> simp only [h] <;> rfl
    · simp [usingWord, bindReply, lookReply, Failure.speculate]

theorem eval_variableLook (kind : DeclarationKind) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (.look kind.lead) =
      if variableAhead src ctx pos = some kind then .hit () pos {} else .fail .miss := by
  rw [Doc.eval_look]
  simp only [variableAhead_eq, variableMatches]
  cases kind <;> simp only [DeclarationKind.lead, letLead, constLead, awaitUsingLead,
    Doc.eval_map, Doc.eval_seq, eval_importToken (src := src) (k := .kwLet) (by decide),
    eval_importToken (src := src) (k := .kwVar) (by decide), eval_importToken (src := src) (k := .kwConst) (by decide),
    eval_importToken (src := src) (k := .kwAwait) (by decide), importToken, DeclarationKind.keyword]
  case usingResource =>
    rw [eval_resourceAhead (src := src), variableAllowed]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => simp
    | ok word =>
      by_cases hw : word.kind = .kwUsing <;> simp [hw, variableAllowed]
  case awaitUsing =>
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => simp [bindReply, lookReply, Failure.speculate]
    | ok word =>
      by_cases hw : word.kind = .kwAwait
      · simp only [ite_eq_left hw, bindReply_assoc, bindReply_pure]
        rw [import_bind_hit]
        have look : ∀ ans : Reply Token, lookReply pos
            (prependReply {tokens := [word]} (bindReply ans (fun _ q => .hit word q {}))) =
              lookReply pos ans := by intro ans; cases ans <;> rfl
        rw [look, eval_resourceAhead (src := src)]
        simp [hw]
      · simp [hw, bindReply, lookReply, Failure.speculate]
  case var =>
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => simp [lookReply, Failure.speculate]
    | ok t => by_cases h : t.kind = .kwVar <;> simp [h, variableAllowed, lookReply, Failure.speculate]
  case letBinding =>
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => simp [bindReply, lookReply, Failure.speculate]
    | ok t =>
      by_cases h : t.kind = .kwLet
      · simp only [ite_eq_left h, variableAllowed, bindReply, Doc.eval]
        rcases scan_cases src ctx t.span.stop with ⟨_, hn⟩ | ⟨id, hn⟩ <;> simp only [hn]
        · rw [ite_eq_left h]; rfl
        rcases Bool.eq_false_or_eq_true (NameRole.ordinary.accepts id.kind || id.kind == .leftBrace ||
          id.kind == .leftBracket) with hw | hw <;> simp only [hw, ite_eq_left h] <;> rfl
      · simp [h, bindReply, lookReply, Failure.speculate]
  case const =>
    simp only [Doc.eval_negative, eval_importToken (src := src) (k := .kwEnum) (by decide), importToken]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => simp [bindReply, lookReply, Failure.speculate]
    | ok t =>
      by_cases h : t.kind = .kwConst
      · simp only [ite_eq_left h, variableAllowed]
        rcases scan_cases src ctx t.span.stop with ⟨_, hn⟩ | ⟨word, hn⟩
        · simp [hn, h, negativeReply, bindReply, lookReply]
        by_cases e : word.kind = .kwEnum <;>
          simp [hn, h, e, negativeReply, bindReply, lookReply, Failure.speculate]
      · simp [h, bindReply, lookReply, Failure.speculate]

end Spec.TypeScript.Full
