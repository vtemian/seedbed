import Spec.TypeScript.Full.ConstructorRun

namespace Spec.TypeScript.Full

open Initial

def constructorEntry (src : Source) (ctx : Context) (pos : Nat)
    (member : Nat → Reply Node) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok kw =>
    if kw.kind = .kwNew then
      match scan src kw.span.stop .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .dot then .fail .miss
        else if t.kind == .eof || primaryLead ctx t.kind then member kw.span.stop
        else .fail (.syntaxError t.span.start)
    else .fail .miss

theorem run_constructorEntry {src : Source} {extra : Rule → Bool} {ctx : Context} {pos : Nat}
    (d : Nat) (on : extra .new_expression = true) (off : extra .member_expression = false) :
    run (incremental extra) src (d + 1) .new_expression ctx pos =
      constructorEntry src ctx pos (run (incremental extra) src d .member_expression ctx) := by
  rw [run_incremental_new_expression d on, newReply, constructorReply, constructorEntry]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok kw =>
    by_cases start : kw.kind = .kwNew
    case neg => simp [start, bindReply]
    simp only [ite_eq_left start, constructorPeek]
    cases scan src kw.span.stop .normal ctx.mode with
    | error => rfl
    | ok t =>
      by_cases dot : t.kind = .dot
      · simp [dot, markReply, prependReply, bindReply]
      by_cases valid : (t.kind == .eof || primaryLead ctx t.kind) = true
      case neg => simp [dot, valid, markReply, prependReply, bindReply]
      have pending := incremental_pending (extra := extra) (r := .member_expression)
        (src := src) (depth := d) (ctx := ctx) (pos := kw.span.stop) (entry := none) rfl off
      simp only [ite_eq_right dot, ite_eq_left valid, run, pending]
      cases d <;> rfl

end Spec.TypeScript.Full
