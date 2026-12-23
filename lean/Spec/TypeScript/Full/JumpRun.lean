import Spec.TypeScript.Full.NameEval
import Spec.TypeScript.Full.TerminatorStep
import Spec.TypeScript.Full.TypeKeywordEval
import Spec.TypeScript.Lexical.Trace

namespace Spec.TypeScript.Full

open Initial

def checkedTermReply (ctx : Context) (pos : Nat) (t : Token) : Reply Terminator → Reply Nat
  | .fail .miss =>
    if ctx.flags.typeProbe then .hit pos pos {} else .fail (.syntaxError t.span.start)
  | .fail reason => .fail reason
  | .hit _ stop tr => .hit stop stop tr

def checkedStopReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Nat :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t => checkedTermReply ctx pos t (terminatorReply pos d t)

def jumpValueReply (src : Source) (ctx : Context) (pos d : Nat) (k : TokenKind) :
    Reply (Option Node) :=
  if k = .kwDebugger then .hit none pos {}
  else
    match scan src pos .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if (termination .statement 0 t).isNone then
        optReply pos (run grammar src d .label_identifier ctx pos)
      else .hit none pos {}

def jumpNode (span : Span) (flags : Flags) (k : TokenKind) (name : Option Node) : Node :=
  if k = .kwBreak then .mk span .breakStatement (.optional name .nil) flags
  else if k = .kwContinue then .mk span .continueStatement (.optional name .nil) flags
  else .mk span .debuggerStatement .nil flags

def jumpRule (k : TokenKind) : Rule :=
  if k = .kwBreak then .break_statement
  else if k = .kwContinue then .continue_statement
  else .debugger_statement

def jumpLabel (k : TokenKind) : String := if k = .kwDebugger then "debugger" else "jump"

def jumpFinish (ctx : Context) (pos : Nat) (k : TokenKind) (kw : Token) (name : Option Node)
    (first : Derivation) : Reply Nat → Reply Node
  | .fail reason => .fail reason
  | .hit stop last rest =>
    .hit (jumpNode ⟨kw.span.start, stop⟩ (.ofContext ctx) k name) last
      ⟨kw :: (first.append rest).tokens,
        ⟨jumpRule k, jumpLabel k, pos, last⟩ :: (first.append rest).marks⟩

def jumpReply (src : Source) (ctx : Context) (pos d : Nat) (k : TokenKind) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok kw =>
    if kw.kind = k then
      if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
        .fail (.syntaxError kw.span.start)
      else
        match jumpValueReply src ctx kw.span.stop d k with
        | .fail reason => .fail reason
        | .hit name next first =>
          jumpFinish ctx pos k kw name first (checkedStopReply src ctx next d)
    else .fail .miss

variable {src : Source} {ctx : Context} {pos d stop : Nat} {r : Rule} {k : TokenKind}
  {tr : Derivation}

theorem checkedStopReply_committed : checkedStopReply src ctx pos d ≠ .fail .miss := by
  unfold checkedStopReply
  split
  · simp
  next t _ =>
    cases terminatorReply pos d t with
    | hit => simp [checkedTermReply]
    | fail reason =>
      cases reason <;> cases hp : ctx.flags.typeProbe <;> simp [checkedTermReply, hp]

theorem jumpValueReply_committed : jumpValueReply src ctx pos d k ≠ .fail .miss := by
  unfold jumpValueReply
  split
  · simp
  split
  · simp
  split
  · cases run grammar src d .label_identifier ctx pos with
    | fail reason => cases reason <;> simp [optReply]
    | hit => simp [optReply]
  · simp

theorem checkedStopReply_bounds {v : Nat} (le : pos ≤ src.length)
    (hit : checkedStopReply src ctx pos d = .hit v stop tr) :
    pos ≤ stop ∧ stop ≤ src.length := by
  unfold checkedStopReply at hit
  split at hit
  · contradiction
  next t hs =>
    unfold terminatorReply at hit
    split at hit
    · contradiction
    split at hit
    · cases hit
      exact (scan_valid hs).1.1.bounds
    split at hit
    · contradiction
    rcases hi : insertion .statement t with _ | (_ | _ | _ | _) <;>
      cases hp : ctx.flags.typeProbe <;>
      simp [hi, automaticReply, markReply, checkedTermReply, hp] at hit <;> grind

theorem jumpValueReply_bounds {v : Option Node} (le : pos ≤ src.length)
    (hit : jumpValueReply src ctx pos d k = .hit v stop tr) :
    pos ≤ stop ∧ stop ≤ src.length := by
  unfold jumpValueReply at hit
  split at hit
  · cases hit
    exact ⟨Nat.le_refl _, le⟩
  split at hit
  · contradiction
  next t hs =>
    split at hit
    · cases d with
      | zero => cases hit
      | succ d =>
        rw [run_label_identifier, hs, nameReply] at hit
        split at hit <;> cases hit
        · exact (scan_valid hs).1.1.bounds
        · exact ⟨Nat.le_refl _, le⟩
    · cases hit
      exact ⟨Nat.le_refl _, le⟩

theorem eval_checkedStop (d : Nat) :
    eval (owner := r) src (run grammar src d) ctx pos (checkedStop (.ref .terminator)) =
      checkedStopReply src ctx pos d := by
  rw [checkedStop, checkedStopReply]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [eval, hs]
  | ok t =>
    simp only [eval_opt, eval, hs, run_terminator_scanned d hs]
    cases terminatorReply pos d t with
    | fail reason =>
      cases reason <;> try rfl
      cases hp : ctx.flags.typeProbe <;> simp [checkedTermReply, optReply, hp, Derivation.append]
    | hit => simp [checkedTermReply, optReply, Derivation.append]

private theorem eval_jumpValue (d : Nat) (k : TokenKind) (nd : k ≠ .kwDebugger) :
    eval (owner := r) src (run grammar src d) ctx pos (jumpValue (.ref .label_identifier)) =
      jumpValueReply src ctx pos d k := by
  rw [jumpValue, eval_opt, jumpValueReply, ite_eq_right nd]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [eval, hs, optReply]
  | ok t =>
    cases he : (termination .statement 0 t).isNone with
    | false => simp [eval, hs, he, optReply]
    | true =>
      simp only [eval, hs, he, ↓reduceIte]
      cases run grammar src d .label_identifier ctx pos <;> rfl

private theorem eval_labelJump (d : Nat) (a : Alternative r) (k : TokenKind) (kind : Kind)
    (fields : Option Node → Fields Node kind.layout) (active : enabled r a ctx = true)
    (ne : k ≠ .eof) (nd : k ≠ .kwDebugger) (hr : jumpRule k = r) (hl : jumpLabel k = a.val)
    (hn : ∀ span name, jumpNode span (.ofContext ctx) k name =
      Node.inContext ctx span kind (fields name)) :
    eval src (run grammar src d) ctx pos (jump a k (.ref .label_identifier) kind fields) =
      jumpReply src ctx pos d k := by
  rw [jump, eval_tag, ite_eq_left active, eval_mapWithContext, eval, eval_typeKeyword k ne,
    jumpReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok kw =>
    by_cases hk : kw.kind = k
    · simp only [ite_eq_left hk]
      cases (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [eval, eval_jumpValue d k nd]
        cases jumpValueReply src ctx kw.span.stop d k with
        | fail => rfl
        | hit name next first =>
          simp only [eval_checkedStop]
          cases checkedStopReply src ctx next d <;>
            simp [markReply, jumpFinish, hn, hr, hl, Derivation.append]
    · simp [hk, markReply]

theorem run_break_statement (d : Nat) :
    run grammar src (d + 1) .break_statement ctx pos = jumpReply src ctx pos d .kwBreak :=
  eval_labelJump (r := .break_statement) d ⟨"jump", by decide⟩ .kwBreak .breakStatement
    (fun n => .optional n .nil) rfl (by decide) (by decide) rfl rfl (fun _ _ => rfl)

theorem run_continue_statement (d : Nat) :
    run grammar src (d + 1) .continue_statement ctx pos = jumpReply src ctx pos d .kwContinue :=
  eval_labelJump (r := .continue_statement) d ⟨"jump", by decide⟩ .kwContinue .continueStatement
    (fun n => .optional n .nil) rfl (by decide) (by decide) rfl rfl (fun _ _ => rfl)

theorem run_debugger_statement (d : Nat) :
    run grammar src (d + 1) .debugger_statement ctx pos = jumpReply src ctx pos d .kwDebugger := by
  change eval src (run grammar src d) ctx pos debuggerStatement = _
  rw [debuggerStatement, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval,
    eval_typeKeyword .kwDebugger (by decide), jumpReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok kw =>
    by_cases hk : kw.kind = .kwDebugger
    · simp only [ite_eq_left hk]
      cases (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, jumpValueReply, eval_checkedStop]
        cases checkedStopReply src ctx kw.span.stop d <;> rfl
    · simp [hk, markReply]

end Spec.TypeScript.Full
