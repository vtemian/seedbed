import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.MemberLook
import Spec.TypeScript.Full.DecoratorListRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

private def memberOther : Body .type_member_list Token :=
  .map (fun (_, _, t) => t)
    (.guard (fun _ (mods, name, t) =>
      (name.isNone && t.kind == .leftBracket) ||
      ((!mods.isEmpty || name.isSome) && afterMemberName t))
      (.seq (.many modifierToken) (.seq (opt literalPropertyToken) (.peek .normal))))

private theorem other_eq :
    Doc.eval src.entry src.bytes call ctx pos (.look memberOther) =
      if memberWords src ctx false pos (src.bytes.length - pos + 1) then .hit () pos {} else .fail .miss := by
  rw [← wordsResult_eq (src := src) false _ (Nat.lt_succ_self _)]
  rw [Doc.eval, memberOther, Doc.eval, Doc.eval, Doc.eval, Doc.eval_many]
  simp only [eval_modifierToken (src := src)]
  cases gather (fun p => tokenChoice (fun t => (modifierSelect t.kind).isSome) src ctx p)
      pos (src.bytes.length - pos + 1) with
  | fail => rfl
  | hit words q tr =>
    simp only [Doc.eval_seq, Doc.eval_opt, eval_literalPropertyToken (src := src), tokenChoice, wordsResult]
    simp only [Doc.eval]
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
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
        cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
        | error => rfl
        | ok after => simp only [Option.isNone, Option.isSome, Bool.or_true, Bool.true_and, Bool.false_and, Bool.false_or]
                      by_cases hit : afterMemberName after = true <;> simp [hit, Failure.speculate]

theorem eval_memberStart :
    Doc.eval src.entry src.bytes call ctx pos memberStart =
      if memberAhead src ctx pos then .hit () pos {} else .fail .miss := by
  change Doc.eval src.entry src.bytes call ctx pos (.look (.choice
    (.guard (fun _ t => memberDirect t.kind) (.peek .normal)) memberOther)) = _
  rw [Doc.eval, Doc.eval_choice, Doc.eval, Doc.eval, memberAhead, memberLook]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    dsimp only
    by_cases h : memberDirect t.kind = true
    · simp [h, choiceReply]
    · simp only [h, choiceReply, Bool.not_false, Bool.true_and, Bool.false_or]
      exact other_eq (src := src)

def memberRead (src : Read.Input) (ctx : Context) (read : Nat → Reply Node) (pos : Nat) : Reply Node :=
  if memberAhead src ctx pos then read pos else .fail .miss

theorem eval_typeMemberStep :
    Doc.eval src.entry src.bytes call ctx pos typeMemberStep = memberRead src ctx (call .type_member ctx) pos := by
  rw [typeMemberStep, Doc.eval, Doc.eval, eval_memberStart (src := src), memberRead]
  cases memberAhead src ctx pos with
  | false => rfl
  | true =>
    simp only [↓reduceIte, Doc.eval_ref]
    cases call .type_member ctx pos <;> rfl

abbrev memberRest (src : Read.Input) (ctx : Context) (read : Nat → Reply Node) :=
  decoratorRest (memberRead src ctx read)

theorem run_incremental_type_member_list (d : Nat) (on : extra .type_member_list = true) :
    Read.run (incremental extra) src (d + 1) .type_member_list ctx pos =
      markReply .type_member_list "list" pos
        (memberRest src ctx (Read.run (incremental extra) src d .type_member ctx)
          pos pos [] (src.bytes.length - pos + 1)) := by
  rw [Read.incremental_step (body := typeMemberList) on rfl (by decide), Read.eval]
  let read := Read.run (incremental extra) src d
  change Doc.eval src.entry src.bytes read ctx pos typeMemberList = _
  rw [typeMemberList, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_map, Doc.eval_seq, Doc.eval_here, Doc.eval_many, eval_typeMemberStep (src := src), bindReply_assoc,
    bindReply_pure, memberRest, decoratorRest]
  cases gather (memberRead src ctx (read .type_member ctx)) pos (src.bytes.length - pos + 1) <;>
    simp [bindReply, Derivation.append]

theorem memberAhead_past (h : src.bytes.length < pos) : memberAhead src ctx pos = false := by
  rw [memberAhead, memberLook]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    have bounds := (Read.scan_valid (src := src) (mode := ctx.mode) (goal := .normal) hs).1.1.bounds
    exact False.elim (Nat.not_le_of_lt h (Nat.le_trans bounds.1 bounds.2))

end Spec.TypeScript.Full
