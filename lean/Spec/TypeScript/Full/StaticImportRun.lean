import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ImportClauseRun
import Spec.TypeScript.Full.ModuleStopRun
import Spec.TypeScript.Full.ImportEval

namespace Spec.TypeScript.Full

open Initial

def staticImportReply (src : Read.Input) (ctx : Context) (pos : Nat) : Reply (Token × Token) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok kw =>
    if kw.kind = .kwImport then
      if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
        .fail (.syntaxError kw.span.start)
      else
        match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal with
        | .error e => .fail (.lexical e)
        | .ok first =>
          if staticImportStart first then .hit (kw, first) kw.span.stop {tokens := [kw]}
          else .fail .miss
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat} {r : Rule}
  {kw first : Token} {tr : Derivation}

theorem staticImport_seen (hit : staticImportReply src ctx pos = .hit (kw, first) stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal = .ok first := by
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
    Doc.eval (owner := r) src.entry src.bytes call ctx pos staticImportKeyword =
      bindReply (staticImportReply src ctx pos) fun pair p => .hit pair.1 p {} := by
  rw [staticImportKeyword, Doc.eval, Doc.eval, eval_importWord (src := src) (by decide), staticImportReply, importWord]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok word =>
    by_cases h : word.kind = .kwImport
    case neg => simp only [ite_eq_right h]; rfl
    simp only [ite_eq_left h]
    by_cases bad : (!ctx.flags.typeProbe && (word.flags.fixed || word.flags.braced)) = true
    · simp only [ite_eq_left bad]; rfl
    simp only [ite_eq_right bad]
    rw [Doc.eval, Doc.eval]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes word.span.stop .normal with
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
