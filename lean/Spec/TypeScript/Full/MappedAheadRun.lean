import Spec.TypeScript.Full.MappedTypeEval
import Spec.TypeScript.Full.Incremental
import Spec.TypeScript.Lookahead

namespace Spec.TypeScript.Full

open Initial

def mappedCheck (src : Source) (mode : Mode) (pos : Nat) (kind : TokenKind) : Bool :=
  match scan src pos .normal mode with
  | .error _ => false
  | .ok t => t.kind == kind

def mappedNameIn (src : Source) (ctx : Context) (pos : Nat) : Bool :=
  match scan src pos .normal ctx.mode with
  | .error _ => false
  | .ok t => arrowName ctx t.kind && mappedCheck src ctx.mode t.span.stop .kwIn

def mappedBracketAhead (src : Source) (ctx : Context) (pos : Nat) : Bool :=
  match scan src pos .normal ctx.mode with
  | .error _ => false
  | .ok t => t.kind == .leftBracket && mappedNameIn src ctx t.span.stop

def mappedLead (src : Source) (ctx : Context) (pos : Nat) : Bool :=
  match scan src pos .normal ctx.mode with
  | .error _ => false
  | .ok t =>
    if t.kind = .plus ∨ t.kind = .minus then mappedCheck src ctx.mode t.span.stop .kwReadonly
    else if t.kind = .kwReadonly then mappedBracketAhead src ctx t.span.stop
    else t.kind == .leftBracket && mappedNameIn src ctx t.span.stop

def mappedOpening (src : Source) (ctx : Context) (pos : Nat) : Option Token :=
  match scan src pos .normal ctx.mode with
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

variable {src : Source} {call : Call Value} {ctx : Context} {pos start : Nat} {t : Token}

private theorem look_map {α β : Type} (f : α → β) (body : Body .mapped_type α) :
    lookReply start (eval src call ctx pos (.map f body)) =
      lookReply start (eval src call ctx pos body) := by
  rw [eval]
  cases eval src call ctx pos body <;> rfl

private theorem look_seq {α β : Type} {a : Body .mapped_type α} {x : α}
    {q : Nat} {tr : Derivation} (b : Body .mapped_type β) (hit : eval src call ctx pos a = .hit x q tr) :
    lookReply start (eval src call ctx pos (.seq a b)) =
      lookReply start (eval src call ctx q b) := by
  rw [eval, hit]
  dsimp only
  cases eval src call ctx q b <;> rfl

private theorem look_nameIn :
    lookReply start (eval src call ctx pos nameIn) = answer start (mappedNameIn src ctx pos) := by
  cases hs : scan src pos .normal ctx.mode with
  | error =>
    simp [nameIn, eval, referenceToken, mappedNameIn, hs, lookReply, Failure.speculate, answer]
  | ok name =>
    by_cases hn : NameRole.ordinary.accepts name.kind = true
    · have hne := NameRole.accepts_ne_eof hn
      cases hp : ctx.permitsReference name.kind with
      | false =>
        simp [nameIn, eval, referenceToken, mappedNameIn, arrowName, hs, hn, hne, hp, jsxEscape,
          lookReply, Failure.speculate, answer]
      | true =>
        cases hk : scan src name.span.stop .normal ctx.mode with
        | error =>
          simp [nameIn, eval, referenceToken, tok, mappedNameIn, mappedCheck, arrowName, hs, hn,
            hne, hp, hk, jsxEscape, lookReply, Failure.speculate, answer]
        | ok kw =>
          by_cases hi : kw.kind = .kwIn <;>
            simp [nameIn, eval, referenceToken, tok, mappedNameIn, mappedCheck, arrowName, hs, hn,
              hne, hp, hk, hi, jsxEscape, lookReply, Failure.speculate, answer]
    · simp [nameIn, eval, referenceToken, mappedNameIn, arrowName, hs, hn,
        lookReply, Failure.speculate, answer]

private theorem look_bracket :
    lookReply start (eval src call ctx pos bracketName) =
      answer start (mappedBracketAhead src ctx pos) := by
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [bracketName, mappedBracketAhead, tok, eval, hs, lookReply, Failure.speculate, answer]
  | ok t =>
    by_cases hk : t.kind = .leftBracket
    · have left : eval (owner := .mapped_type) src call ctx pos (tok .leftBracket) =
          .hit t t.span.stop {tokens := [t]} := by simp [tok, eval, hs, hk]
      rw [bracketName, look_seq nameIn left, look_nameIn]
      simp [mappedBracketAhead, hs, hk]
    · simp [bracketName, mappedBracketAhead, tok, eval, hs, hk, lookReply, Failure.speculate, answer]

private theorem look_plain (hs : scan src pos .normal ctx.mode = .ok t) :
    lookReply start (eval src call ctx pos plainHead) =
      answer start (if t.kind = .kwReadonly then mappedBracketAhead src ctx t.span.stop
        else t.kind == .leftBracket && mappedNameIn src ctx t.span.stop) := by
  rw [plainHead, look_map]
  by_cases kw : t.kind = .kwReadonly
  · have hit : eval (owner := .mapped_type) src call ctx pos (opt (tok .kwReadonly)) =
        .hit (some t) t.span.stop {tokens := [t]} := by
      simp [eval_opt, optReply, tok, eval, hs, kw]
    rw [look_seq bracketName hit, look_bracket, ite_eq_left kw]
  · have miss : eval (owner := .mapped_type) src call ctx pos (opt (tok .kwReadonly)) =
        .hit none pos {} := by simp [eval_opt, optReply, tok, eval, hs, kw]
    rw [look_seq bracketName miss, look_bracket, ite_eq_right kw, mappedBracketAhead, hs]

private theorem look_signed (hs : scan src pos .normal ctx.mode = .ok t)
    (sign : t.kind = .plus ∨ t.kind = .minus) :
    lookReply start (eval src call ctx pos signedHead) =
      answer start (mappedCheck src ctx.mode t.span.stop .kwReadonly) := by
  have hit : eval (owner := .mapped_type) src call ctx pos (.choice (tok .plus) (tok .minus)) =
      .hit t t.span.stop {tokens := [t]} := by
    rcases sign with hp | hm
    · simp [eval, tok, hs, hp]
    · simp [eval, tok, hs, hm]
  rw [signedHead, look_map, look_seq (tok .kwReadonly) hit]
  cases hk : scan src t.span.stop .normal ctx.mode with
  | error => simp [eval, tok, mappedCheck, hk, answer, lookReply, Failure.speculate]
  | ok kw =>
    by_cases h : kw.kind = .kwReadonly <;>
      simp [eval, tok, mappedCheck, hk, h, answer, lookReply, Failure.speculate]

private theorem choice_end (a : Reply Token) : choiceReply a (.fail .miss) = a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

private theorem look_lead :
    lookReply start (eval src call ctx pos (.choice signedHead plainHead)) =
      answer start (mappedLead src ctx pos) := by
  rw [eval_choice, mappedLead]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [signedHead, eval, tok, hs, answer, choiceReply, lookReply, Failure.speculate]
  | ok t =>
    dsimp only
    by_cases sign : t.kind = .plus ∨ t.kind = .minus
    · have plain : eval src call ctx pos plainHead = .fail .miss := by
        rcases sign with hp | hm
        · simp [plainHead, bracketName, eval_opt, optReply, eval, tok, hs, hp]
        · simp [plainHead, bracketName, eval_opt, optReply, eval, tok, hs, hm]
      rw [plain, choice_end, look_signed hs sign, ite_eq_left sign]
    · have h := not_or.mp sign
      have miss : eval src call ctx pos signedHead = .fail .miss := by
        simp [signedHead, eval, tok, hs, h.1, h.2]
      rw [miss, ite_eq_right sign]
      exact look_plain hs

private theorem ahead_eq : mappedAhead =
    .look (.seq (tok .leftBrace) (.choice signedHead plainHead)) := rfl

theorem eval_mappedOpen :
    eval src call ctx pos mappedOpen =
      match mappedOpening src ctx pos with
      | none => .fail .miss
      | some left => .hit left left.span.stop {tokens := [left]} := by
  rw [mappedOpen, eval, eval, ahead_eq, eval_look, mappedOpening]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [eval, tok, hs, lookReply, Failure.speculate]
  | ok t =>
    by_cases hk : t.kind = .leftBrace
    · have left : eval (owner := .mapped_type) src call ctx pos (tok .leftBrace) =
          .hit t t.span.stop {tokens := [t]} := by simp [tok, eval, hs, hk]
      rw [look_seq _ left, look_lead]
      cases ahead : mappedLead src ctx t.span.stop <;>
        simp [hk, answer, left, ahead, Derivation.append]
    · simp [eval, tok, hs, hk, lookReply, Failure.speculate]

theorem mappedOpening_scan (hit : mappedOpening src ctx pos = some t) :
    scan src pos .normal ctx.mode = .ok t ∧ t.kind = .leftBrace := by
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
    pos < t.span.stop ∧ t.span.stop ≤ src.length := by
  obtain ⟨hs, hk⟩ := mappedOpening_scan hit
  exact scan_progress hs (by rw [hk]; decide)

end Spec.TypeScript.Full
