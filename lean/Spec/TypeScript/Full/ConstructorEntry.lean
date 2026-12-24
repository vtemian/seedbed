import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ConstructorRun

namespace Spec.TypeScript.Full

open Initial

def constructorEntry (src : Read.Input) (ctx : Context) (pos : Nat)
    (member : Nat → Reply Node) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok kw =>
    if kw.kind = .kwNew then
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .dot then .fail .miss
        else if t.kind == .eof || primaryLead ctx t.kind then member kw.span.stop
        else .fail (.syntaxError t.span.start)
    else .fail .miss

theorem run_constructorEntry {src : Read.Input} {extra : Rule → Bool} {ctx : Context} {pos : Nat}
    (d : Nat) (on : extra .new_expression = true) (off : extra .member_expression = false) :
    Read.run (incremental extra) src (d + 1) .new_expression ctx pos =
      constructorEntry src ctx pos (Read.run (incremental extra) src d .member_expression ctx) := by
  rw [run_incremental_new_expression d on, newReply, constructorReply, constructorEntry]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok kw =>
    by_cases start : kw.kind = .kwNew
    case neg => simp [start, bindReply]
    simp only [ite_eq_left start, constructorPeek]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
    | error => rfl
    | ok t =>
      by_cases dot : t.kind = .dot
      · simp [dot, markReply, prependReply, bindReply]
      by_cases valid : (t.kind == .eof || primaryLead ctx t.kind) = true
      case neg => simp [dot, valid, markReply, prependReply, bindReply]
      have pending := Read.incremental_pending (extra := extra) (r := .member_expression)
        (src := src) (depth := d) (ctx := ctx) (pos := kw.span.stop) rfl off
      simp only [ite_eq_right dot, ite_eq_left valid, pending]
      cases d <;> rfl

end Spec.TypeScript.Full
