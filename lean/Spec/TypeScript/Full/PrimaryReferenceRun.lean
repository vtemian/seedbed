import Spec.TypeScript.Full.TypeReferenceRun
import Spec.TypeScript.Full.AnnotationRun

namespace Spec.TypeScript.Full

open Initial

def primaryValid (k : TokenKind) : Bool :=
  NameRole.genericType.accepts k || k == .privateIdentifier || k == .kwNew ||
    dottedKeywords.any (fun x => x.token == k) || k == .eof

def ordinaryReference (src : Source) (ctx : Context) (pos : Nat)
    (read : Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t => if primaryValid t.kind then cutReply pos read else .fail (.syntaxError t.span.start)

def recoveryOpener (k : TokenKind) : Bool := k == .dot || k == .less

def recoveryEnabled (src : Source) (ctx : Context) (pos : Nat) : Except Diagnostic Bool :=
  if ctx.flags.typeProbe then
    match scan src pos .typeDelimiter ctx.mode with
    | .error e => .error e
    | .ok t => .ok (recoveryOpener t.kind)
  else .ok false

def recoveryAnswer {α : Type} (ctx : Context) (pos : Nat) (r : Reply α) : Reply Node :=
  match r with
  | .fail why => .fail why
  | .hit _ stop tr => .hit (Node.missingType ctx pos) stop tr

def recoveryDot (ctx : Context) (pos : Nat) (dot : Token) (right : Reply Node) : Reply Node :=
  prependReply {tokens := [dot]}
    (choiceReply right (.hit (Node.missingType ctx pos) dot.span.stop {}))

def recoveryAfter (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .dot then
      recoveryDot ctx pos t
        (choiceReply (recoveryAnswer ctx pos (call .type_reference ctx t.span.stop))
          (recoveryAnswer ctx pos (namedTypeArguments src ctx false t.span.stop
            (call .type_arguments ctx t.span.stop))))
    else if t.precedingLineBreak then .fail .miss
    else recoveryAnswer ctx pos (call .type_arguments ctx pos)

def primaryRecovery (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  match recoveryEnabled src ctx pos with
  | .error e => .fail (.lexical e)
  | .ok true => recoveryAfter src ctx pos call
  | .ok false => .fail .miss

def primaryReferenceReply (src : Source) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  markReply .primary_type "reference" pos (choiceReply (primaryRecovery src ctx pos call)
    (ordinaryReference src ctx pos (call .type_reference ctx pos)))

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

private def argumentsOnly : Body .primary_type Unit :=
  .map (fun _ => ())
    (.seq (.guard (fun _ t => !t.precedingLineBreak) (.peek .normal)) (.ref .type_arguments))

private def recoveredDotBody : Body .primary_type Unit :=
  .choice (.map (fun _ => ()) (.ref .type_reference)) argumentsOnly

private def dotPart : Body .primary_type Unit :=
  .map (fun _ => ()) (.seq (tok .dot) (opt recoveredDotBody))

private def opening : Body .primary_type Node :=
  missingTypeAt (.guard (fun _ t => recoveryOpener t.kind) (.peek .typeDelimiter))

private def discard {α : Type} (r : Reply α) : Reply Unit :=
  match r with
  | .fail why => .fail why
  | .hit _ stop tr => .hit () stop tr

private theorem eval_argumentsOnly :
    eval src call ctx pos argumentsOnly =
      discard (namedTypeArguments src ctx false pos (call .type_arguments ctx pos)) := by
  rw [argumentsOnly, eval, eval, eval, eval, namedTypeArguments]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hl : t.precedingLineBreak = true <;>
      simp [hl, namedTypeAttach, eval_ref, discard, Derivation.append] <;>
      cases call .type_arguments ctx pos <;> rfl

private theorem eval_recoveredDotBody (start : Nat) :
    recoveryAnswer ctx start (eval src call ctx pos recoveredDotBody) =
      choiceReply (recoveryAnswer ctx start (call .type_reference ctx pos))
        (recoveryAnswer ctx start (namedTypeArguments src ctx false pos
          (call .type_arguments ctx pos))) := by
  rw [recoveredDotBody, eval_choice, eval, eval_ref, eval_argumentsOnly]
  cases call .type_reference ctx pos with
  | hit => rfl
  | fail why =>
    cases why
    case miss => cases namedTypeArguments src ctx false pos (call .type_arguments ctx pos) <;> rfl
    all_goals rfl

private theorem eval_recoveryAfter :
    recoveryAnswer ctx pos (eval (owner := .primary_type) src call ctx pos
      (.choice dotPart argumentsOnly)) = recoveryAfter src ctx pos call := by
  rw [eval_choice, dotPart, eval, eval, tok, eval, recoveryAfter]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases dot : t.kind = .dot
    · have he : t.kind ≠ .eof := by rw [dot]; decide
      simp only [ite_eq_left (And.intro dot he), ite_eq_left dot, eval_opt]
      rw [← eval_recoveredDotBody]
      cases eval src call ctx t.span.stop recoveredDotBody with
      | hit => rfl
      | fail why => cases why <;> rfl
    · by_cases hl : t.precedingLineBreak = true <;>
        simp [dot, eval_argumentsOnly, namedTypeArguments, namedTypeAttach, hs, hl, choiceReply,
          discard, recoveryAnswer] <;> cases call .type_arguments ctx pos <;> rfl

theorem eval_primaryRecovery :
    eval src call ctx pos missingTypeName = primaryRecovery src ctx pos call := by
  change eval (owner := .primary_type) src call ctx pos
    (.map Prod.fst (.seq opening (.choice dotPart argumentsOnly))) = _
  rw [eval, eval, primaryRecovery, recoveryEnabled]
  cases probe : ctx.flags.typeProbe with
  | false => simp [opening, missingTypeAt, eval, probe]
  | true =>
    cases hs : scan src pos .typeDelimiter ctx.mode with
    | error => simp [opening, missingTypeAt, eval, probe, hs]
    | ok t =>
      cases hk : recoveryOpener t.kind with
      | false => simp [opening, missingTypeAt, eval, probe, hs, hk]
      | true =>
        have head : eval src call ctx pos opening =
            .hit (Node.missingType ctx pos) pos {} := by
          simp [opening, missingTypeAt, eval, probe, hs, hk, Node.missingType, Derivation.append]
        rw [head]
        simp only [hk, ↓reduceIte]
        rw [← eval_recoveryAfter]
        cases eval (owner := .primary_type) src call ctx pos (.choice dotPart argumentsOnly) <;> rfl

def primaryOrdinary : Body .primary_type Node :=
  let lead : Body .primary_type Token := .validate (fun _ t =>
    if primaryValid t.kind then none else some t.span.start) (.peek .normal)
  .map Prod.snd (.seq lead (.cut (.ref .type_reference)))

theorem eval_primaryOrdinary :
    eval src call ctx pos primaryOrdinary =
      ordinaryReference src ctx pos (call .type_reference ctx pos) := by
  rw [primaryOrdinary, eval, eval, eval, eval, ordinaryReference]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    simp only [eval_cut, eval_ref]
    cases primaryValid t.kind with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      cases cutReply pos (call .type_reference ctx pos) <;> rfl

end Spec.TypeScript.Full
