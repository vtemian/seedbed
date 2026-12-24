import Spec.TypeScript.Full.TerminatorEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos : Nat}

def writtenReply (r : Rule) (label : String) (pos : Nat) (t : Token) : Reply Terminator :=
  .hit (.written t.span) t.span.stop ⟨[t], [⟨r, label, pos, t.span.stop⟩]⟩

def automaticReply (pos : Nat) : Option Insertion → Reply Terminator
  | some .eof =>
    .hit (.inserted pos .eof) pos ⟨[], [⟨.automatic_semicolon, "eof", pos, pos⟩]⟩
  | some .closeBrace =>
    .hit (.inserted pos .closeBrace) pos ⟨[], [⟨.automatic_semicolon, "close_brace", pos, pos⟩]⟩
  | some .lineBreak =>
    .hit (.inserted pos .lineBreak) pos ⟨[], [⟨.automatic_semicolon, "line_break", pos, pos⟩]⟩
  | _ => .fail .miss

theorem run_automatic_semicolon_step (d : Nat) :
    run grammar src (d + 1) .automatic_semicolon ctx pos =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t => automaticReply pos (insertion .statement t) := by
  cases hs : scan src pos .normal ctx.mode with
  | error => exact run_automatic_error d hs
  | ok t =>
    rcases hi : insertion .statement t with _ | (_ | _ | _ | _)
    all_goals simpa only [hi, automaticReply] using run_automatic d hs

theorem run_for_separator_step (d : Nat) :
    run grammar src (d + 1) .for_separator ctx pos =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .semicolon then writtenReply .for_separator "explicit" pos t
        else .fail .miss := by
  change eval src (run grammar src d) ctx pos forSeparator = _
  cases hs : scan src pos .normal ctx.mode with
  | error =>
    simp only [forSeparator, written, eval, hs]
    rfl
  | ok t =>
    by_cases hk : t.kind = .semicolon <;>
      simp only [forSeparator, written, eval, hs, hk] <;> rfl

def terminatorReply (pos d : Nat) (t : Token) : Reply Terminator :=
  if d = 0 then .fail .exhausted
  else if t.kind = .semicolon then writtenReply .terminator "explicit" pos t
  else if d = 1 then .fail .exhausted
  else markReply .terminator "automatic" pos (automaticReply pos (insertion .statement t))

theorem run_terminator_child (d : Nat) :
    run grammar src (d + 1) .terminator ctx pos =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .semicolon then writtenReply .terminator "explicit" pos t
        else markReply .terminator "automatic" pos (run grammar src d .automatic_semicolon ctx pos) := by
  change eval src (run grammar src d) ctx pos terminator = _
  rw [terminator, written, eval_choice, eval_tag, ite_eq_left (by rfl),
    eval_tag, ite_eq_left (by rfl), eval_ref]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [eval, hs, choiceReply, markReply]
  | ok t =>
    by_cases hk : t.kind = .semicolon <;>
      simp [eval, hs, hk, choiceReply, markReply, writtenReply]

theorem run_terminator_step (d : Nat) :
    run grammar src (d + 1) .terminator ctx pos =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t => terminatorReply pos (d + 1) t := by
  rw [run_terminator_child]
  cases hs : scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    cases d with
    | zero => simp [terminatorReply, run, markReply]
    | succ d => simp [run_automatic_semicolon_step d, hs, terminatorReply]

theorem run_terminator_scanned {t : Token} (d : Nat) (hs : scan src pos .normal ctx.mode = .ok t) :
    run grammar src d .terminator ctx pos = terminatorReply pos d t := by
  cases d with
  | zero => rfl
  | succ d => rw [run_terminator_step, hs]

theorem run_type_member_terminator_step (d : Nat) :
    run grammar src (d + 1) .type_member_terminator ctx pos =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .comma then writtenReply .type_member_terminator "comma" pos t
        else markReply .type_member_terminator "semicolon" pos (terminatorReply pos d t) := by
  change eval src (run grammar src d) ctx pos typeMemberTerminator = _
  rw [typeMemberTerminator, eval_choice, eval_tag, ite_eq_left (by rfl),
    eval_tag, ite_eq_left (by rfl), eval_ref]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [eval, hs, choiceReply, markReply]
  | ok t =>
    rw [run_terminator_scanned d hs]
    by_cases hk : t.kind = .comma <;>
      simp [eval, hs, hk, choiceReply, markReply, writtenReply]

theorem terminator_miss_doWhile {d : Nat}
    (h : run grammar src d .terminator ctx pos = .fail .miss) :
    ∃ t, scan src pos .normal ctx.mode = .ok t ∧ insertion .doWhile t = some .doWhile := by
  change runTermination src ctx pos d .statement = .fail .miss at h
  rw [termination_exact (by simp [h])] at h
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [hs] at h
  | ok t =>
    have miss : (termination .statement pos t).isSome ≠ true := by
      intro hit
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hit
      simp [hs, terminationReply, hv] at h
    simp only [ne_eq, termination_statement_iff, not_or] at miss
    exact ⟨t, rfl, by simp [insertion, miss.1, miss.2.1, miss.2.2.1, miss.2.2.2]⟩

def insertedDoWhile (pos : Nat) : Reply Terminator :=
  .hit (.inserted pos .doWhile) pos ⟨[], [⟨.do_while_terminator, "same_line", pos, pos⟩]⟩

theorem run_do_while_terminator_step (d : Nat) :
    run grammar src (d + 1) .do_while_terminator ctx pos =
      choiceReply (markReply .do_while_terminator "ordinary" pos (run grammar src d .terminator ctx pos))
        (insertedDoWhile pos) := by
  change eval src (run grammar src d) ctx pos doWhileTerminator = _
  rw [doWhileTerminator, eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref]
  cases h : run grammar src d .terminator ctx pos with
  | hit => rfl
  | fail reason =>
    cases reason <;> try rfl
    obtain ⟨t, hs, hi⟩ := terminator_miss_doWhile h
    simp only [inserted, eval, hs, hi]
    rfl

end Spec.TypeScript.Full
