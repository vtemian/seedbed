import Spec.TypeScript.Full.TerminatorStep
import Spec.TypeScript.Full.ReadCombinators

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {ctx : Context} {pos : Nat}

theorem run_automatic_semicolon_step (d : Nat) :
    Read.run grammar src (d + 1) .automatic_semicolon ctx pos =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t => automaticReply pos (insertion .statement t) := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos automaticSemicolon = _
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    simp only [automaticSemicolon, inserted, Doc.eval, hs]
    rfl
  | ok t =>
    rcases hi : insertion .statement t with _ | (_ | _ | _ | _)
    all_goals
      simp only [automaticSemicolon, inserted, Doc.eval, hs, hi]
      rfl

theorem run_for_separator_step (d : Nat) :
    Read.run grammar src (d + 1) .for_separator ctx pos =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .semicolon then writtenReply .for_separator "explicit" pos t
        else .fail .miss := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos forSeparator = _
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    simp only [forSeparator, written, Doc.eval, hs]
    rfl
  | ok t =>
    by_cases hk : t.kind = .semicolon <;>
      simp only [forSeparator, written, Doc.eval, hs, hk] <;> rfl

theorem run_terminator_child (d : Nat) :
    Read.run grammar src (d + 1) .terminator ctx pos =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .semicolon then writtenReply .terminator "explicit" pos t
        else markReply .terminator "automatic" pos (Read.run grammar src d .automatic_semicolon ctx pos) := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos terminator = _
  rw [terminator, written, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl),
    Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [Doc.eval, hs, choiceReply, markReply]
  | ok t =>
    by_cases hk : t.kind = .semicolon <;>
      simp [Doc.eval, hs, hk, choiceReply, markReply, writtenReply]

theorem run_terminator_step (d : Nat) :
    Read.run grammar src (d + 1) .terminator ctx pos =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t => terminatorReply pos (d + 1) t := by
  rw [run_terminator_child]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    cases d with
    | zero => simp [terminatorReply, Read.run, markReply]
    | succ d => simp [run_automatic_semicolon_step d, hs, terminatorReply]

theorem run_terminator_scanned {t : Token} (d : Nat) (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Read.run grammar src d .terminator ctx pos = terminatorReply pos d t := by
  cases d with
  | zero => rfl
  | succ d => rw [run_terminator_step, hs]

theorem run_type_member_terminator_step (d : Nat) :
    Read.run grammar src (d + 1) .type_member_terminator ctx pos =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .comma then writtenReply .type_member_terminator "comma" pos t
        else markReply .type_member_terminator "semicolon" pos (terminatorReply pos d t) := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos typeMemberTerminator = _
  rw [typeMemberTerminator, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl),
    Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [Doc.eval, hs, choiceReply, markReply]
  | ok t =>
    rw [run_terminator_scanned d hs]
    by_cases hk : t.kind = .comma <;>
      simp [Doc.eval, hs, hk, choiceReply, markReply, writtenReply]

theorem terminator_miss_doWhile {d : Nat}
    (h : Read.run grammar src d .terminator ctx pos = .fail .miss) :
    ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ insertion .doWhile t = some .doWhile := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [run_terminator_step] at h
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => simp [hs] at h
    | ok t =>
      refine ⟨t, rfl, ?_⟩
      rw [hs] at h
      by_cases semi : t.kind = .semicolon
      · simp [terminatorReply, semi, writtenReply] at h
      cases d
      · simp [terminatorReply, semi] at h
      by_cases eof : t.kind = .eof
      · simp [terminatorReply, semi, insertion, eof, automaticReply, markReply] at h
      by_cases close : t.kind = .rightBrace
      · simp [terminatorReply, semi, insertion, eof, close, automaticReply, markReply] at h
      cases line : t.precedingLineBreak
      · simp [insertion, semi, eof, close, line]
      simp [terminatorReply, semi, insertion, eof, close, line, automaticReply, markReply] at h

theorem run_do_while_terminator_step (d : Nat) :
    Read.run grammar src (d + 1) .do_while_terminator ctx pos =
      choiceReply (markReply .do_while_terminator "ordinary" pos (Read.run grammar src d .terminator ctx pos))
        (insertedDoWhile pos) := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos doWhileTerminator = _
  rw [doWhileTerminator, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref]
  cases h : Read.run grammar src d .terminator ctx pos with
  | hit => rfl
  | fail reason =>
    cases reason <;> try rfl
    obtain ⟨t, hs, hi⟩ := terminator_miss_doWhile h
    simp only [inserted, Doc.eval, hs, hi]
    rfl

end Spec.TypeScript.Full.Read
