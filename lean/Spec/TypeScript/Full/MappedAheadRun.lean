import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.MappedTypeEval
import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Lookahead

namespace Spec.TypeScript.Full

open Initial

def mappedCheck (src : Read.Input) (mode : Mode) (pos : Nat) (kind : TokenKind) : Bool :=
  match Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t => t.kind == kind

def mappedNameIn (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t => arrowName ctx t.kind && mappedCheck src ctx.mode t.span.stop .kwIn

def mappedBracketAhead (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t => t.kind == .leftBracket && mappedNameIn src ctx t.span.stop

def mappedLead (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t =>
    if t.kind = .plus ∨ t.kind = .minus then mappedCheck src ctx.mode t.span.stop .kwReadonly
    else if t.kind = .kwReadonly then mappedBracketAhead src ctx t.span.stop
    else t.kind == .leftBracket && mappedNameIn src ctx t.span.stop

def mappedOpening (src : Read.Input) (ctx : Context) (pos : Nat) : Option Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => none
  | .ok t => if t.kind == .leftBrace && mappedLead src ctx t.span.stop then some t else none

private def nameIn : Body .mapped_type (Token × Token) :=
  .seq referenceToken (tok .kwIn)

private def bracketName : Body .mapped_type (Token × Token × Token) :=
  .seq (tok .leftBracket) nameIn

private def signedHead : Body .mapped_type Token :=
  .map Prod.snd (.seq (.choice (tok .plus) (tok .minus)) (tok .kwReadonly))

private def plainHead : Body .mapped_type Token :=
  .map (fun (_, _, _, t) => t) (.seq (opt (tok .kwReadonly)) bracketName)

private def answer (start : Nat) (ok : Bool) : Reply Unit :=
  if ok then .hit () start {} else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start : Nat} {t : Token}

private theorem look_map {α β : Type} (f : α → β) (body : Body .mapped_type α) :
    lookReply start (Doc.eval src.entry src.bytes call ctx pos (.map f body)) =
      lookReply start (Doc.eval src.entry src.bytes call ctx pos body) := by
  rw [Doc.eval]
  cases Doc.eval src.entry src.bytes call ctx pos body <;> rfl

private theorem look_seq {α β : Type} {a : Body .mapped_type α} {x : α}
    {q : Nat} {tr : Derivation} (b : Body .mapped_type β) (hit : Doc.eval src.entry src.bytes call ctx pos a = .hit x q tr) :
    lookReply start (Doc.eval src.entry src.bytes call ctx pos (.seq a b)) =
      lookReply start (Doc.eval src.entry src.bytes call ctx q b) := by
  rw [Doc.eval, hit]
  dsimp only
  cases Doc.eval src.entry src.bytes call ctx q b <;> rfl

private theorem look_nameIn :
    lookReply start (Doc.eval src.entry src.bytes call ctx pos nameIn) = answer start (mappedNameIn src ctx pos) := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    simp [nameIn, Doc.eval, referenceToken, mappedNameIn, hs, lookReply, Failure.speculate, answer]
  | ok name =>
    by_cases hn : NameRole.ordinary.accepts name.kind = true
    · have hne := NameRole.accepts_ne_eof hn
      cases hp : ctx.permitsReference name.kind with
      | false =>
        simp [nameIn, Doc.eval, referenceToken, mappedNameIn, arrowName, hs, hn, hne, hp, jsxEscape,
          lookReply, Failure.speculate, answer]
      | true =>
        cases hk : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes name.span.stop .normal with
        | error =>
          simp [nameIn, Doc.eval, referenceToken, tok, mappedNameIn, mappedCheck, arrowName, hs, hn,
            hne, hp, hk, jsxEscape, lookReply, Failure.speculate, answer]
        | ok kw =>
          by_cases hi : kw.kind = .kwIn <;>
            simp [nameIn, Doc.eval, referenceToken, tok, mappedNameIn, mappedCheck, arrowName, hs, hn,
              hne, hp, hk, hi, jsxEscape, lookReply, Failure.speculate, answer]
    · simp [nameIn, Doc.eval, referenceToken, mappedNameIn, arrowName, hs, hn,
        lookReply, Failure.speculate, answer]

private theorem look_bracket :
    lookReply start (Doc.eval src.entry src.bytes call ctx pos bracketName) =
      answer start (mappedBracketAhead src ctx pos) := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [bracketName, mappedBracketAhead, tok, Doc.eval, hs, lookReply, Failure.speculate, answer]
  | ok t =>
    by_cases hk : t.kind = .leftBracket
    · have left : Doc.eval (owner := .mapped_type) src.entry src.bytes call ctx pos (tok .leftBracket) =
          .hit t t.span.stop {tokens := [t]} := by simp [tok, Doc.eval, hs, hk]
      rw [bracketName, look_seq nameIn left, look_nameIn]
      simp [mappedBracketAhead, hs, hk]
    · simp [bracketName, mappedBracketAhead, tok, Doc.eval, hs, hk, lookReply, Failure.speculate, answer]

private theorem look_plain (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    lookReply start (Doc.eval src.entry src.bytes call ctx pos plainHead) =
      answer start (if t.kind = .kwReadonly then mappedBracketAhead src ctx t.span.stop
        else t.kind == .leftBracket && mappedNameIn src ctx t.span.stop) := by
  rw [plainHead, look_map]
  by_cases kw : t.kind = .kwReadonly
  · have hit : Doc.eval (owner := .mapped_type) src.entry src.bytes call ctx pos (opt (tok .kwReadonly)) =
        .hit (some t) t.span.stop {tokens := [t]} := by
      simp [Doc.eval_opt, optReply, tok, Doc.eval, hs, kw]
    rw [look_seq bracketName hit, look_bracket, ite_eq_left kw]
  · have miss : Doc.eval (owner := .mapped_type) src.entry src.bytes call ctx pos (opt (tok .kwReadonly)) =
        .hit none pos {} := by simp [Doc.eval_opt, optReply, tok, Doc.eval, hs, kw]
    rw [look_seq bracketName miss, look_bracket, ite_eq_right kw, mappedBracketAhead, hs]

private theorem look_signed (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (sign : t.kind = .plus ∨ t.kind = .minus) :
    lookReply start (Doc.eval src.entry src.bytes call ctx pos signedHead) =
      answer start (mappedCheck src ctx.mode t.span.stop .kwReadonly) := by
  have hit : Doc.eval (owner := .mapped_type) src.entry src.bytes call ctx pos (.choice (tok .plus) (tok .minus)) =
      .hit t t.span.stop {tokens := [t]} := by
    rcases sign with hp | hm
    · simp [Doc.eval, tok, hs, hp]
    · simp [Doc.eval, tok, hs, hm]
  rw [signedHead, look_map, look_seq (tok .kwReadonly) hit]
  cases hk : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
  | error => simp [Doc.eval, tok, mappedCheck, hk, answer, lookReply, Failure.speculate]
  | ok kw =>
    by_cases h : kw.kind = .kwReadonly <;>
      simp [Doc.eval, tok, mappedCheck, hk, h, answer, lookReply, Failure.speculate]

private theorem choice_end (a : Reply Token) : choiceReply a (.fail .miss) = a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

private theorem look_lead :
    lookReply start (Doc.eval src.entry src.bytes call ctx pos (.choice signedHead plainHead)) =
      answer start (mappedLead src ctx pos) := by
  rw [Doc.eval_choice, mappedLead]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [signedHead, Doc.eval, tok, hs, answer, choiceReply, lookReply, Failure.speculate]
  | ok t =>
    dsimp only
    by_cases sign : t.kind = .plus ∨ t.kind = .minus
    · have plain : Doc.eval src.entry src.bytes call ctx pos plainHead = .fail .miss := by
        rcases sign with hp | hm
        · simp [plainHead, bracketName, Doc.eval_opt, optReply, Doc.eval, tok, hs, hp]
        · simp [plainHead, bracketName, Doc.eval_opt, optReply, Doc.eval, tok, hs, hm]
      rw [plain, choice_end, look_signed hs sign, ite_eq_left sign]
    · have h := not_or.mp sign
      have miss : Doc.eval src.entry src.bytes call ctx pos signedHead = .fail .miss := by
        simp [signedHead, Doc.eval, tok, hs, h.1, h.2]
      rw [miss, ite_eq_right sign]
      exact look_plain hs

private theorem ahead_eq : mappedAhead =
    .look (.seq (tok .leftBrace) (.choice signedHead plainHead)) := rfl

theorem eval_mappedOpen :
    Doc.eval src.entry src.bytes call ctx pos mappedOpen =
      match mappedOpening src ctx pos with
      | none => .fail .miss
      | some left => .hit left left.span.stop {tokens := [left]} := by
  rw [mappedOpen, Doc.eval, Doc.eval, ahead_eq, Doc.eval_look, mappedOpening]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [Doc.eval, tok, hs, lookReply, Failure.speculate]
  | ok t =>
    by_cases hk : t.kind = .leftBrace
    · have left : Doc.eval (owner := .mapped_type) src.entry src.bytes call ctx pos (tok .leftBrace) =
          .hit t t.span.stop {tokens := [t]} := by simp [tok, Doc.eval, hs, hk]
      rw [look_seq _ left, look_lead]
      cases ahead : mappedLead src ctx t.span.stop <;>
        simp [hk, answer, left, ahead, Derivation.append]
    · simp [Doc.eval, tok, hs, hk, lookReply, Failure.speculate]

theorem mappedOpening_scan (hit : mappedOpening src ctx pos = some t) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .leftBrace := by
  unfold mappedOpening at hit
  split at hit
  · contradiction
  next left hs =>
    split at hit
    next ok =>
      cases hit
      exact ⟨hs, eq_of_beq (Bool.and_eq_true_iff.mp ok).1⟩
    · contradiction

theorem mappedOpening_progress (hit : mappedOpening src ctx pos = some t) :
    pos < t.span.stop ∧ t.span.stop ≤ src.bytes.length := by
  obtain ⟨hs, hk⟩ := mappedOpening_scan hit
  exact Read.scan_progress (src := src) hs (by rw [hk]; decide)

end Spec.TypeScript.Full
