import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeArgumentRun
import Spec.TypeScript.Full.TypeProbeEval

namespace Spec.TypeScript.Full

open Initial

inductive AngleSite where
  | strict
  | expression

def AngleSite.owner : AngleSite → Rule
  | .strict => .type_arguments
  | .expression => .type_arguments_in_expression

def AngleSite.right {r : Rule} : AngleSite → Body r Token
  | .strict => typeClose .greater typeArgumentClose
  | .expression => tok .greater

def AngleSite.goal : AngleSite → Goal
  | .strict => .typeDelimiter
  | .expression => .normal

def AngleSite.missing (ctx : Context) : AngleSite → Bool
  | .strict => ctx.flags.typeProbe
  | .expression => false

def AngleSite.blame (pos : Nat) (t : Token) : AngleSite → Nat
  | .strict => t.span.start
  | .expression => pos

def AngleSite.resolve (site : AngleSite) (src : Read.Input) (ctx : Context) : Reply Delimited → Reply Delimited :=
  match site with
  | .strict => id
  | .expression => typeProbeReply src ctx

def angleClose (site : AngleSite) (src : Read.Input) (ctx : Context) (start : Nat)
    (items : Items Node) : Reply Delimited :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes items.span.stop site.goal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .greater then
      .hit ⟨⟨start, t.span.stop⟩, items⟩ t.span.stop {tokens := [t]}
    else if site.missing ctx then
      .hit ⟨⟨start, items.span.stop⟩, items⟩ items.span.stop {}
    else .fail (.syntaxError (site.blame items.span.stop t))

def angleListReply (site : AngleSite) (src : Read.Input) (ctx : Context) (pos : Nat)
    (read : Nat → Reply Node) : Reply Delimited :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter with
  | .error e => site.resolve src ctx (.fail (.lexical e))
  | .ok left =>
    if left.kind = .less then
      markReply site.owner "list" pos
        (site.resolve src ctx (prependReply {tokens := [left]}
          (commaCollect src ctx (emptyArrayItems left.span.stop)
            (angleItem src ctx read) (angleClose site src ctx left.span.start))))
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}
  {extra : Rule → Bool} {r : Rule}

private theorem eval_angleClose (site : AngleSite) :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (.cut site.right) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos site.goal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .greater then .hit t t.span.stop {tokens := [t]}
        else if site.missing ctx then
          .hit ⟨.greater, ⟨pos, pos⟩, [], .typeDelimiter, .plain⟩ pos {}
        else .fail (.syntaxError (site.blame pos t)) := by
  rw [Doc.eval_cut]
  cases site with
  | strict =>
    rw [AngleSite.right, AngleSite.goal]
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter with
    | error => cases hp : ctx.flags.typeProbe <;>
        simp [typeClose, typeArgumentClose, Doc.eval, hp, hs, cutReply]
    | ok t =>
      cases hp : ctx.flags.typeProbe <;> by_cases hk : t.kind = .greater <;>
        simp [typeClose, typeArgumentClose, Doc.eval, hp, hs, hk, cutReply, Derivation.append,
          AngleSite.missing, AngleSite.blame]
  | expression =>
    rw [AngleSite.right, tok, Doc.eval, AngleSite.goal]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => rfl
    | ok t =>
      by_cases hk : t.kind = .greater <;>
        simp [hk, cutReply, AngleSite.missing, AngleSite.blame]

private theorem resolve_list_mark (site : AngleSite) (a : Reply Delimited) :
    site.resolve src ctx (markReply site.owner "list" pos a) =
      markReply site.owner "list" pos (site.resolve src ctx a) := by
  cases site with
  | strict => rfl
  | expression =>
    cases a with
    | fail => rfl
    | hit v q tr =>
      simp only [AngleSite.resolve, markReply, typeProbeReply]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
      | error => rfl
      | ok t => cases h : typeFollowLabel src ctx t <;> simp [h]

private theorem eval_angleListReply (site : AngleSite) :
    site.resolve src ctx (markReply site.owner "list" pos (Doc.eval (owner := site.owner)
      src.entry src.bytes call ctx pos (.map (fun e => Delimited.mk e.span e.value)
        (.delimited (.tok .typeDelimiter .less) (.commaItems typeListItem true true) site.right)))) =
      angleListReply site src ctx pos (call .type_argument ctx) := by
  rw [resolve_list_mark, Doc.eval, Form.delimited, Doc.eval, Doc.eval, Doc.eval, angleListReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .typeDelimiter with
  | error => cases site <;> rfl
  | ok left =>
    by_cases hk : left.kind = .less
    case neg =>
      simp only [hk, false_and, ↓reduceIte]
      cases site <;> rfl
    have he : left.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
    rw [Doc.eval, Doc.eval_cut, eval_commaItemsTail (src := src) _ rfl]
    simp only [eval_angleItemReply (src := src), commaCollect]
    cases hi : commaItemsTail src ctx (emptyArrayItems left.span.stop)
        (angleItem src ctx (call .type_argument ctx)) with
    | fail why =>
      cases why
      case miss => exact False.elim (commaItemsTail_committed hi)
      all_goals rfl
    | hit items next tr =>
      simp only [cutReply, eval_angleClose (src := src), bindReply, angleClose, commaItemsTail_span hi]
      cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next site.goal with
      | error => rfl
      | ok t =>
        by_cases ht : t.kind = .greater
        · simp only [ite_eq_left ht]; rfl
        simp only [ite_eq_right ht]
        cases site.missing ctx <;> rfl

theorem run_incremental_type_arguments_list (d : Nat) (on : extra .type_arguments = true) :
    Read.run (incremental extra) src (d + 1) .type_arguments ctx pos =
      if src.language.typed then
        angleListReply .strict src ctx pos (Read.run (incremental extra) src d .type_argument ctx)
      else .fail .miss := by
  rw [Read.incremental_angle (body := typeArguments) on rfl rfl]
  split
  case isFalse => rfl
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos typeArguments = _
  rw [typeArguments, Doc.eval_tag, ite_eq_left (by rfl)]
  exact eval_angleListReply (src := src) (call := Read.run (incremental extra) src d) .strict

theorem run_incremental_expression_arguments_list (d : Nat)
    (on : extra .type_arguments_in_expression = true) :
    Read.run (incremental extra) src (d + 1) .type_arguments_in_expression ctx pos =
      if src.language.typed then
        angleListReply .expression src ctx pos (Read.run (incremental extra) src d .type_argument ctx)
      else .fail .miss := by
  rw [Read.incremental_angle (body := typeArgumentsInExpression) on rfl rfl]
  split
  case isFalse => rfl
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos typeArgumentsInExpression = _
  rw [typeArgumentsInExpression_result, expressionTypeList, Doc.eval_tag, ite_eq_left (by rfl)]
  exact eval_angleListReply (src := src) (call := Read.run (incremental extra) src d) .expression

end Spec.TypeScript.Full
