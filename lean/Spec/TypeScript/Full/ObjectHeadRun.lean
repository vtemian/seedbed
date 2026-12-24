import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.FunctionStarRun
import Spec.TypeScript.Full.ModifierGroupHit
import Spec.TypeScript.Full.SignatureTailRun
import Spec.TypeScript.Full.AccessorLeadRun
import Spec.TypeScript.Full.PropertyNameRun
import Spec.TypeScript.Full.SpreadRun

namespace Spec.TypeScript.Full

open Initial

def objectFirst (src : Read.Input) (ctx : Context) (pos : Nat) : Reply Token :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t => .hit t pos {}

def objectMods (src : Read.Input) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) :=
  optReply pos (modifierGroupsReply src d extra ctx pos)

def memberMods (src : Read.Input) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) :
    Reply (Option (Items Node)) :=
  if ctx.flags.classMember.isSome then .hit none pos {} else objectMods src ctx pos d extra

def objectQuestion (src : Read.Input) (ctx : Context) (pos : Nat) : Reply (Option Node) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .question then
      .hit (some (Node.inContext ctx t.span .questionToken .nil)) t.span.stop {tokens := [t]}
    else .hit none pos {}

def objectBang (src : Read.Input) (ctx : Context) (pos : Nat) (enabled : Bool) : Reply (Option Node) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if enabled && t.kind == .bang then
      .hit (some (Node.inContext ctx t.span .exclamationToken .nil)) t.span.stop {tokens := [t]}
    else .hit none pos {}

def objectMarks (src : Read.Input) (ctx : Context) (pos : Nat) (enabled : Bool) :
    Reply (Option Node × Option Node) :=
  bindReply (objectQuestion src ctx pos) fun question p =>
    bindReply (objectBang src ctx p enabled) fun bang q => .hit (question, bang) q {}

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {r : Rule} {extra : Rule → Bool}
  {call : Call Value}

theorem eval_objectFirst :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (.peek .normal) = objectFirst src ctx pos := by
  rw [Doc.eval, objectFirst]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> rfl

theorem eval_memberModifiers :
    Doc.eval (owner := r) src.entry src.bytes (Read.run (incremental extra) src d) ctx pos memberModifiers =
      memberMods src ctx pos d extra := by
  rw [memberModifiers, Doc.eval_choice, Doc.eval_map, Doc.eval, Doc.eval, Doc.eval_opt, eval_modifierGroups (src := src), memberMods]
  cases ctx.flags.classMember.isSome <;> rfl

theorem eval_objectQuestion :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (opt (tokenNode .question .questionToken .nil)) =
      objectQuestion src ctx pos := by
  unfold tokenNode
  rw [Doc.eval_opt, Doc.eval_importMap, eval_importToken (src := src) (by decide), importToken, objectQuestion]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => by_cases h : t.kind = .question <;> simp [h, optReply, bindReply, Derivation.append]

theorem eval_objectBang :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos (opt (tokenNode .bang .exclamationToken .nil)) =
      objectBang src ctx pos true := by
  unfold tokenNode
  rw [Doc.eval_opt, Doc.eval_importMap, eval_importToken (src := src) (by decide), importToken, objectBang]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => by_cases h : t.kind = .bang <;> simp [h, optReply, bindReply, Derivation.append]

theorem eval_methodBang :
    Doc.eval (owner := r) src.entry src.bytes call ctx pos
      (opt (.guard (fun c _ => c.flags.classMember.isNone) (tokenNode .bang .exclamationToken .nil))) =
      objectBang src ctx pos ctx.flags.classMember.isNone := by
  unfold tokenNode
  rw [Doc.eval_opt, Doc.eval, Doc.eval_importMap, eval_importToken (src := src) (by decide), importToken, objectBang]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .bang <;> cases ctx.flags.classMember.isNone <;>
      simp [h, bindReply, optReply, Derivation.append]

end Spec.TypeScript.Full
