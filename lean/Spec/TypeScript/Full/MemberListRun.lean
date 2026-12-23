import Spec.TypeScript.Full.MemberLook
import Spec.TypeScript.Full.DecoratorListRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private def memberOther : Body .type_member_list Token :=
  .map (fun (_, _, t) => t)
    (.guard (fun _ (mods, name, t) =>
      (name.isNone && t.kind == .leftBracket) ||
      ((!mods.isEmpty || name.isSome) && afterMemberName t))
      (.seq (.many modifierToken) (.seq (opt literalPropertyToken) (.peek .normal))))

private theorem other_eq :
    eval src call ctx pos (.look memberOther) =
      if memberWords src ctx false pos (src.length - pos + 1) then .hit () pos {} else .fail .miss := by
  rw [← wordsResult_eq false _ (Nat.lt_succ_self _)]
  rw [eval, memberOther, eval, eval, eval, eval_many]
  simp only [eval_modifierToken]
  cases gather (fun p => tokenChoice (fun t => (modifierSelect t.kind).isSome) src ctx p)
      pos (src.length - pos + 1) with
  | fail => rfl
  | hit words q tr =>
    simp only [eval_seq, eval_opt, eval_literalPropertyToken, tokenChoice, wordsResult]
    simp only [eval]
    cases hs : scan src q .normal ctx.mode with
    | error => rfl
    | ok t =>
      cases hl : memberLiteral t with
      | false =>
        simp only [memberLast, hl, Bool.false_eq_true, ↓reduceIte, optReply, bindReply, hs,
          Bool.false_or, Bool.or_false, Option.isNone, Option.isSome, Bool.true_and]
        by_cases hit : (t.kind == TokenKind.leftBracket || !words.isEmpty && afterMemberName t) = true <;>
          simp [hit, Failure.speculate]
      | true =>
        simp only [memberLast, hl, ↓reduceIte, optReply, bindReply]
        cases scan src t.span.stop .normal ctx.mode with
        | error => rfl
        | ok after => simp only [Option.isNone, Option.isSome, Bool.or_true, Bool.true_and, Bool.false_and, Bool.false_or]
                      by_cases hit : afterMemberName after = true <;> simp [hit, Failure.speculate]

theorem eval_memberStart :
    eval src call ctx pos memberStart =
      if memberAhead src ctx pos then .hit () pos {} else .fail .miss := by
  change eval src call ctx pos (.look (.choice
    (.guard (fun _ t => memberDirect t.kind) (.peek .normal)) memberOther)) = _
  rw [eval, eval_choice, eval, eval, memberAhead, memberLook]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    dsimp only
    by_cases h : memberDirect t.kind = true
    · simp [h, choiceReply]
    · simp only [h, choiceReply, Bool.not_false, Bool.true_and, Bool.false_or]
      exact other_eq

def memberRead (src : Source) (ctx : Context) (read : Nat → Reply Node) (pos : Nat) : Reply Node :=
  if memberAhead src ctx pos then read pos else .fail .miss

theorem eval_typeMemberStep :
    eval src call ctx pos typeMemberStep = memberRead src ctx (call .type_member ctx) pos := by
  rw [typeMemberStep, eval, eval, eval_memberStart, memberRead]
  cases memberAhead src ctx pos with
  | false => rfl
  | true =>
    simp only [↓reduceIte, eval_ref]
    cases call .type_member ctx pos <;> rfl

abbrev memberRest (src : Source) (ctx : Context) (read : Nat → Reply Node) :=
  decoratorRest (memberRead src ctx read)

theorem run_incremental_type_member_list (d : Nat) (on : extra .type_member_list = true) :
    run (incremental extra) src (d + 1) .type_member_list ctx pos =
      markReply .type_member_list "list" pos
        (memberRest src ctx (run (incremental extra) src d .type_member ctx)
          pos pos [] (src.length - pos + 1)) := by
  rw [run, incremental_step (body := typeMemberList) on rfl]
  let read := run (incremental extra) src d
  change eval src read ctx pos typeMemberList = _
  rw [typeMemberList, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_map, eval_seq, eval_here, eval_many, eval_typeMemberStep, bindReply_assoc,
    bindReply_pure, memberRest, decoratorRest]
  cases gather (memberRead src ctx (read .type_member ctx)) pos (src.length - pos + 1) <;>
    simp [bindReply, Derivation.append]

theorem memberAhead_past (h : src.length < pos) : memberAhead src ctx pos = false := by
  rw [memberAhead, memberLook, scan, ite_eq_left h]

end Spec.TypeScript.Full
