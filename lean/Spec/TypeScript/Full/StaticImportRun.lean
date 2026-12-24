import Spec.TypeScript.Full.ImportClauseRun
import Spec.TypeScript.Full.ModuleStopRun
import Spec.TypeScript.Full.ImportEval

namespace Spec.TypeScript.Full

open Initial

def staticImportReply (src : Source) (ctx : Context) (pos : Nat) : Reply (Token × Token) :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok kw =>
    if kw.kind = .kwImport then
      if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
        .fail (.syntaxError kw.span.start)
      else
        match scan src kw.span.stop .normal ctx.mode with
        | .error e => .fail (.lexical e)
        | .ok first =>
          if staticImportStart first then .hit (kw, first) kw.span.stop {tokens := [kw]}
          else .fail .miss
    else .fail .miss

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {r : Rule}
  {kw first : Token} {tr : Derivation}

theorem staticImport_seen (hit : staticImportReply src ctx pos = .hit (kw, first) stop tr) :
    scan src stop .normal ctx.mode = .ok first := by
  unfold staticImportReply at hit
  split at hit
  · contradiction
  split at hit
  · split at hit
    · contradiction
    split at hit
    · contradiction
    next t hs =>
      split at hit
      · cases hit; exact hs
      · contradiction
  · contradiction

theorem eval_staticImport :
    eval (owner := r) src call ctx pos staticImportKeyword =
      bindReply (staticImportReply src ctx pos) fun pair p => .hit pair.1 p {} := by
  rw [staticImportKeyword, eval, eval, eval_importWord (by decide), staticImportReply, importWord]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok word =>
    by_cases h : word.kind = .kwImport
    case neg => simp only [ite_eq_right h]; rfl
    simp only [ite_eq_left h]
    by_cases bad : (!ctx.flags.typeProbe && (word.flags.fixed || word.flags.braced)) = true
    · simp only [ite_eq_left bad]; rfl
    simp only [ite_eq_right bad]
    rw [eval, eval]
    cases scan src word.span.stop .normal ctx.mode with
    | error => rfl
    | ok token =>
      simp only
      cases staticImportStart token <;> rfl

theorem module_last_choice (a : Reply Node) : choiceReply a (.fail .miss) = a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> rfl

theorem module_first_choice (a : Reply Node) : choiceReply (.fail .miss) a = a := rfl

theorem module_prepend_hit {α : Type} (a : α) (p : Nat) (trace : Derivation) :
    prependReply trace (.hit a p {}) = .hit a p trace := by
  simp [prependReply, Derivation.append]

end Spec.TypeScript.Full
