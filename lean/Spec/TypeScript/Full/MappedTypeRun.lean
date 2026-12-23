import Spec.TypeScript.Full.ComputedNameRun
import Spec.TypeScript.Full.MappedAheadRun

namespace Spec.TypeScript.Full

open Initial

def mappedBinderReply (src : Source) (call : Call Value) (ctx : Context) (pos : Nat)
    (first : Derivation) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .leftBracket then
      prependReply (first.append {tokens := [t]})
        (cutReply t.span.stop (call .mapped_type_parameter ctx t.span.stop))
    else .fail (.syntaxError t.span.start)

def mappedFrontReply (src : Source) (call : Call Value) (ctx : Context) (left : Token)
    (modifier : Reply Node) : Reply Node :=
  match modifier with
  | .fail .miss => mappedBinderReply src call ctx left.span.stop {tokens := [left]}
  | .fail why => .fail why
  | .hit _ pos tr => mappedBinderReply src call ctx pos ⟨left :: tr.tokens, tr.marks⟩

def mappedTypeReply (src : Source) (d : Nat) (extra : Rule → Bool) (ctx : Context)
    (pos : Nat) : Reply Node :=
  match mappedOpening src ctx pos with
  | none => .fail .miss
  | some left => mappedFrontReply src (run (incremental extra) src d) ctx left
      (run grammar src d .readonly_modifier ctx left.span.stop)

private def bracketIssue (src : Source) (ctx : Context) (pos d : Nat) : Failure :=
  match scan src pos .normal ctx.mode with
  | .error e => .lexical e
  | .ok t =>
    if t.kind = .leftBracket then
      if d = 0 then .exhausted else .pending .mapped_type_parameter
    else .syntaxError t.span.start

variable {src : Source} {ctx : Context} {pos d : Nat} {extra : Rule → Bool} {left : Token}

private theorem bracket_committed : bracketIssue src ctx pos d ≠ .miss := by
  unfold bracketIssue
  split
  · simp
  split
  · split <;> simp
  · simp

private theorem eval_mappedBinder (off : extra .mapped_type_parameter = false) :
    eval src (run (incremental extra) src d) ctx pos mappedBinder =
      .fail (bracketIssue src ctx pos d) := by
  rw [mappedBinder, Form.delimited, eval, eval, eval_requiredRight (kind := .leftBracket) (by decide),
    bracketIssue]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .leftBracket
    · simp only [ite_eq_left h]
      rw [eval, eval_cut, eval, eval_ref, run, incremental_pending rfl off]
      cases d <;> rfl
    · simp only [ite_eq_right h]

private theorem mappedBinderReply_off (off : extra .mapped_type_parameter = false)
    (tr : Derivation) :
    mappedBinderReply src (run (incremental extra) src d) ctx pos tr =
      .fail (bracketIssue src ctx pos d) := by
  rw [mappedBinderReply, bracketIssue]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .leftBracket
    · simp only [ite_eq_left h, run, incremental_pending (r := .mapped_type_parameter) rfl off]
      cases d <;> rfl
    · simp only [ite_eq_right h]

private def frontIssue (src : Source) (ctx : Context) (pos d : Nat) (modifier : Reply Node) : Failure :=
  match modifier with
  | .fail .miss => bracketIssue src ctx pos d
  | .fail why => why
  | .hit _ q _ => bracketIssue src ctx q d

private theorem front_committed (modifier : Reply Node) :
    frontIssue src ctx pos d modifier ≠ .miss := by
  cases modifier with
  | fail why => cases why <;> first | exact bracket_committed | (intro h; cases h)
  | hit => exact bracket_committed

private theorem readonly_eq :
    run (incremental extra) src d .readonly_modifier ctx pos =
      run grammar src d .readonly_modifier ctx pos :=
  congrFun (congrFun (incremental_available (extra := extra) (src := src) (entry := none)
    (depth := d) (r := .readonly_modifier) rfl) ctx) pos

private theorem eval_mappedBody (off : extra .mapped_type_parameter = false) :
    eval src (run (incremental extra) src d) ctx pos mappedBody =
      .fail (frontIssue src ctx pos d (run grammar src d .readonly_modifier ctx pos)) := by
  rw [mappedBody, eval_seq, eval_opt, eval_ref, readonly_eq]
  simp only [eval_seq, eval_mappedBinder off]
  cases run grammar src d .readonly_modifier ctx pos with
  | fail why => cases why <;> rfl
  | hit => rfl

private theorem mappedFrontReply_off (off : extra .mapped_type_parameter = false)
    (modifier : Reply Node) :
    mappedFrontReply src (run (incremental extra) src d) ctx left modifier =
      .fail (frontIssue src ctx left.span.stop d modifier) := by
  cases modifier with
  | fail why => cases why <;> first | rfl | exact mappedBinderReply_off off _
  | hit => exact mappedBinderReply_off off _

theorem eval_mappedType (off : extra .mapped_type_parameter = false) :
    eval src (run (incremental extra) src d) ctx pos mappedType =
      mappedTypeReply src d extra ctx pos := by
  rw [mappedType, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, Form.delimited,
    eval, eval, eval_mappedOpen, mappedTypeReply]
  cases mappedOpening src ctx pos with
  | none => rfl
  | some left =>
    dsimp only
    rw [eval, eval_cut, eval_mappedBody off, mappedFrontReply_off off]
    cases issue : frontIssue src ctx left.span.stop d
        (run grammar src d .readonly_modifier ctx left.span.stop) <;>
      first | rfl | exact False.elim (front_committed _ issue)

theorem run_incremental_mapped_type (d : Nat) (on : extra .mapped_type = true)
    (off : extra .mapped_type_parameter = false) :
    run (incremental extra) src (d + 1) .mapped_type ctx pos =
      mappedTypeReply src d extra ctx pos := by
  rw [run, incremental_step (body := mappedType) on rfl]
  exact eval_mappedType off

theorem mappedPrefix_progress {modifier : Option Node} {q : Nat} {first : Derivation}
    {bracket : Token} (openHit : mappedOpening src ctx pos = some left)
    (front : optReply left.span.stop (run grammar src d .readonly_modifier ctx left.span.stop) =
      .hit modifier q first)
    (hs : scan src q .normal ctx.mode = .ok bracket) (hk : bracket.kind = .leftBracket) :
    pos < bracket.span.stop ∧ bracket.span.stop ≤ src.length := by
  have opened := mappedOpening_progress openHit
  have step := scan_progress hs (by rw [hk]; decide)
  have cursor : left.span.stop ≤ q := by
    cases hm : run grammar src d .readonly_modifier ctx left.span.stop with
    | fail why =>
      rw [hm] at front
      cases why <;> cases front
      exact Nat.le_refl _
    | hit n stop tr =>
      rw [hm] at front
      cases front
      exact Nat.le_of_lt (Ranks.run_progress grammar_checked (r := .readonly_modifier) rfl opened.2 hm).1
  exact ⟨Nat.lt_trans (Nat.lt_of_lt_of_le opened.1 cursor) step.1, step.2⟩

end Spec.TypeScript.Full
