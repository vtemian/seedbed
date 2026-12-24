import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadDepth
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.AutomaticEval

namespace Spec.TypeScript.Full

open Initial

def terminationMarks (site : SemicolonSite) (pos : Nat) (value : Terminator) : List Mark :=
  let ordinary := fun (marks : List Mark) =>
    if site = .doWhile then ⟨.do_while_terminator, "ordinary", pos, value.stop⟩ :: marks
    else marks
  let implicitMarks := fun label => ordinary
    [⟨.terminator, "automatic", pos, pos⟩, ⟨.automatic_semicolon, label, pos, pos⟩]
  match site, value with
  | .forHeader, .written s => [⟨.for_separator, "explicit", pos, s.stop⟩]
  | _, .written s => ordinary [⟨.terminator, "explicit", pos, s.stop⟩]
  | _, .inserted _ .doWhile => [⟨.do_while_terminator, "same_line", pos, pos⟩]
  | _, .inserted _ .eof => implicitMarks "eof"
  | _, .inserted _ .closeBrace => implicitMarks "close_brace"
  | _, .inserted _ .lineBreak => implicitMarks "line_break"

def terminationTokens (next : Token) : Terminator → List Token
  | .written _ => [next]
  | .inserted .. => []

def terminationReply (site : SemicolonSite) (pos : Nat) (next : Token) : Reply Terminator :=
  match termination site pos next with
  | none => .fail .miss
  | some value =>
    .hit value value.stop ⟨terminationTokens next value, terminationMarks site pos value⟩

variable {src : Source} {ctx : Context} {pos : Nat} {t : Token}

theorem run_terminator (d : Nat) (hs : scan src pos .normal ctx.mode = .ok t) :
    run grammar src (d + 2) .terminator ctx pos = terminationReply .statement pos t := by
  change eval src (run grammar src (d + 1)) ctx pos terminator = _
  by_cases hk : t.kind = .semicolon
  · simp only [terminator, written, eval, hs, hk, terminationReply, termination]
    rfl
  rcases hi : insertion .statement t with _ | (_ | _ | _ | _)
  case some.doWhile => simp [insertion] at hi; grind
  all_goals
    simp only [terminator, written, eval, hs, hk, run_automatic d hs, hi,
      terminationReply, termination]
    rfl

theorem Read.run_terminator {src : Read.Input} (d : Nat) (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Read.run grammar src (d + 2) .terminator ctx pos = terminationReply .statement pos t := by
  change Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx pos terminator = _
  by_cases hk : t.kind = .semicolon
  · simp only [terminator, written, Doc.eval, hs, hk, terminationReply, termination]
    rfl
  rcases hi : insertion .statement t with _ | (_ | _ | _ | _)
  case some.doWhile => simp [insertion] at hi; grind
  all_goals
    simp only [terminator, written, Doc.eval, hs, hk, Read.run_automatic d hs, hi,
      terminationReply, termination]
    rfl

def typeMemberReply (pos : Nat) (next : Token) : Reply Terminator :=
  if next.kind = .comma then
    .hit (.written next.span) next.span.stop
      ⟨[next], [⟨.type_member_terminator, "comma", pos, next.span.stop⟩]⟩
  else markReply .type_member_terminator "semicolon" pos (terminationReply .statement pos next)

theorem run_type_member_terminator {src : Read.Input} (d : Nat) :
    Read.run grammar src (d + 3) .type_member_terminator ctx pos =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok next => typeMemberReply pos next := by
  change Doc.eval src.entry src.bytes (Read.run grammar src (d + 2)) ctx pos typeMemberTerminator = _
  rw [typeMemberTerminator, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl),
    Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [Doc.eval, hs, markReply, choiceReply]
  | ok next =>
    rw [Read.run_terminator d hs]
    by_cases hk : next.kind = .comma <;>
      simp [Doc.eval, hs, hk, typeMemberReply, markReply, choiceReply]

theorem type_member_terminator_exact {src : Read.Input} {depth : Nat}
    (h : Read.run grammar src depth .type_member_terminator ctx pos ≠ .fail .exhausted) :
    Read.run grammar src depth .type_member_terminator ctx pos =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok next => typeMemberReply pos next := by
  rw [← run_type_member_terminator depth]
  exact (Read.run_mono (Nat.le_add_right _ 3) h).symm

theorem run_for_separator (d : Nat) (hs : scan src pos .normal ctx.mode = .ok t) :
    run grammar src (d + 1) .for_separator ctx pos = terminationReply .forHeader pos t := by
  change eval src (run grammar src d) ctx pos forSeparator = _
  by_cases hk : t.kind = .semicolon <;>
    simp only [forSeparator, written, eval, hs, hk, terminationReply, termination_forHeader] <;> rfl

theorem Read.run_for_separator {src : Read.Input} (d : Nat) (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Read.run grammar src (d + 1) .for_separator ctx pos = terminationReply .forHeader pos t := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos forSeparator = _
  by_cases hk : t.kind = .semicolon <;>
    simp only [forSeparator, written, Doc.eval, hs, hk, terminationReply, termination_forHeader] <;> rfl

theorem run_do_while_terminator (d : Nat) (hs : scan src pos .normal ctx.mode = .ok t) :
    run grammar src (d + 3) .do_while_terminator ctx pos = terminationReply .doWhile pos t := by
  change eval src (run grammar src (d + 2)) ctx pos doWhileTerminator = _
  simp only [doWhileTerminator, inserted, eval, hs, run_terminator d hs]
  by_cases hk : t.kind = .semicolon
  · simp only [terminationReply, termination, hk]
    rfl
  by_cases he : t.kind = .eof
  · simp only [terminationReply, termination, insertion, he]
    rfl
  by_cases hb : t.kind = .rightBrace
  · simp only [terminationReply, termination, insertion, hb]
    rfl
  cases hl : t.precedingLineBreak <;>
    simp only [terminationReply, termination, insertion, hk, he, hb, hl] <;> rfl

theorem Read.run_do_while_terminator {src : Read.Input} (d : Nat) (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Read.run grammar src (d + 3) .do_while_terminator ctx pos = terminationReply .doWhile pos t := by
  change Doc.eval src.entry src.bytes (Read.run grammar src (d + 2)) ctx pos doWhileTerminator = _
  simp only [doWhileTerminator, inserted, Doc.eval, hs, Read.run_terminator d hs]
  by_cases hk : t.kind = .semicolon
  · simp only [terminationReply, termination, hk]
    rfl
  by_cases he : t.kind = .eof
  · simp only [terminationReply, termination, insertion, he]
    rfl
  by_cases hb : t.kind = .rightBrace
  · simp only [terminationReply, termination, insertion, hb]
    rfl
  cases hl : t.precedingLineBreak <;>
    simp only [terminationReply, termination, insertion, hk, he, hb, hl] <;> rfl

def runTermination (src : Source) (ctx : Context) (pos depth : Nat) : SemicolonSite → Reply Terminator
  | .statement => run grammar src depth .terminator ctx pos
  | .forHeader => run grammar src depth .for_separator ctx pos
  | .doWhile => run grammar src depth .do_while_terminator ctx pos

def Read.runTermination (src : Read.Input) (ctx : Context) (pos depth : Nat) : SemicolonSite → Reply Terminator
  | .statement => Read.run grammar src depth .terminator ctx pos
  | .forHeader => Read.run grammar src depth .for_separator ctx pos
  | .doWhile => Read.run grammar src depth .do_while_terminator ctx pos

theorem run_termination (site : SemicolonSite) (d : Nat) :
    runTermination src ctx pos (d + 3) site =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok token => terminationReply site pos token := by
  cases hs : scan src pos .normal ctx.mode with
  | error err =>
    have failed (n : Nat) : run grammar src (n + 1) .terminator ctx pos = .fail (.lexical err) := by
      change eval src (run grammar src n) ctx pos terminator = _
      simp only [terminator, written, eval, hs]
      rfl
    cases site with
    | statement => exact failed (d + 2)
    | forHeader =>
      change eval src (run grammar src (d + 2)) ctx pos forSeparator = _
      simp only [forSeparator, written, eval, hs]
      rfl
    | doWhile =>
      change eval src (run grammar src (d + 2)) ctx pos doWhileTerminator = _
      simp only [doWhileTerminator, inserted, eval, hs, failed (d + 1)]
      rfl
  | ok t =>
    cases site with
    | statement => exact run_terminator (d + 1) hs
    | forHeader => exact run_for_separator (d + 2) hs
    | doWhile => exact run_do_while_terminator d hs

theorem Read.run_termination {src : Read.Input} (site : SemicolonSite) (d : Nat) :
    Read.runTermination src ctx pos (d + 3) site =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok token => terminationReply site pos token := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error err =>
    have failed (n : Nat) : Read.run grammar src (n + 1) .terminator ctx pos = .fail (.lexical err) := by
      change Doc.eval src.entry src.bytes (Read.run grammar src n) ctx pos terminator = _
      simp only [terminator, written, Doc.eval, hs]
      rfl
    cases site with
    | statement => exact failed (d + 2)
    | forHeader =>
      change Doc.eval src.entry src.bytes (Read.run grammar src (d + 2)) ctx pos forSeparator = _
      simp only [forSeparator, written, Doc.eval, hs]
      rfl
    | doWhile =>
      change Doc.eval src.entry src.bytes (Read.run grammar src (d + 2)) ctx pos doWhileTerminator = _
      simp only [doWhileTerminator, inserted, Doc.eval, hs, failed (d + 1)]
      rfl
  | ok t =>
    cases site with
    | statement => exact Read.run_terminator (d + 1) hs
    | forHeader => exact Read.run_for_separator (d + 2) hs
    | doWhile => exact Read.run_do_while_terminator d hs

theorem termination_exact {depth : Nat} {site : SemicolonSite}
    (h : runTermination src ctx pos depth site ≠ .fail .exhausted) :
    runTermination src ctx pos depth site =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok token => terminationReply site pos token := by
  rw [← run_termination site depth]
  cases site <;> exact (run_mono (Nat.le_add_right _ 3) h).symm

theorem Read.termination_exact {src : Read.Input} {depth : Nat} {site : SemicolonSite}
    (h : Read.runTermination src ctx pos depth site ≠ .fail .exhausted) :
    Read.runTermination src ctx pos depth site =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok token => terminationReply site pos token := by
  rw [← Read.run_termination site depth]
  cases site <;> exact (Read.run_mono (Nat.le_add_right _ 3) h).symm

variable {depth stop : Nat} {site : SemicolonSite} {trace : Derivation}

theorem termination_hit {src : Read.Input} {value : Terminator}
    (h : Read.runTermination src ctx pos depth site = .hit value stop trace) :
    ∃ next, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok next ∧
      termination site pos next = some value ∧ stop = value.stop ∧
      trace.marks = terminationMarks site pos value ∧
      trace.tokens = terminationTokens next value := by
  rw [Read.termination_exact (by simp [h])] at h
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error e => simp [hs] at h
  | ok next =>
    simp only [hs, terminationReply] at h
    cases ht : termination site pos next with
    | none => simp [ht] at h
    | some result =>
      rw [ht] at h
      cases h
      exact ⟨next, rfl, ht, rfl, rfl, rfl⟩

theorem implicit_termination {src : Read.Input} {p : Nat} {reason : Insertion}
    (h : Read.runTermination src ctx pos depth site = .hit (.inserted p reason) stop trace) :
    p = pos ∧ stop = pos ∧ trace.tokens = [] ∧
      trace.marks = terminationMarks site pos (.inserted pos reason) := by
  obtain ⟨_, _, ht, he, hm, htoks⟩ := termination_hit h
  obtain ⟨rfl, _⟩ := inserted_iff.mp ht
  exact ⟨rfl, he, htoks, hm⟩

theorem written_termination {src : Read.Input} {s : Span}
    (h : Read.runTermination src ctx pos depth site = .hit (.written s) stop trace) :
    ∃ next, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok next ∧ next.kind = .semicolon ∧
      next.span = s ∧ stop = s.stop ∧ trace.tokens = [next] := by
  obtain ⟨next, hs, ht, he, _, htoks⟩ := termination_hit h
  obtain ⟨hk, hspan⟩ := written_iff.mp ht
  exact ⟨next, hs, hk, hspan, he, htoks⟩

end Spec.TypeScript.Full
