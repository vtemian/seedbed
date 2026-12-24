import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ModifierGroupRun

namespace Spec.TypeScript.Full

open Initial

def typeModifierLead (ctx : Context) (t : Token) : Bool :=
  t.kind == .kwIn || t.kind == .kwConst || typeParameterName ctx t

def typeModifiersReply (src : Read.Input) (ctx : Context) (pos d : Nat) :
    Reply (Option (Items Node)) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok first =>
    if typeModifierLead ctx first then
      match Read.run grammar src d .modifier_list (ctx.enter .typeParameterModifiers) pos with
      | .fail .miss => .hit none pos {}
      | .fail why => .fail why
      | .hit mods stop tr =>
        match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal with
        | .error e => .fail (.lexical e)
        | .ok t =>
          if typeParameterName ctx t then
            .hit (some mods) stop { tr with marks := ⟨.type_parameter, "modifiers", pos, stop⟩ :: tr.marks }
          else .fail (.syntaxError t.span.start)
    else .hit none pos {}

variable {src : Read.Input} {ctx : Context} {pos d stop : Nat} {extra : Rule → Bool}
  {mods : Items Node} {tr : Derivation}

theorem eval_typeModifiers (d : Nat) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (opt parameterModifiers) =
      typeModifiersReply src ctx pos d := by
  rw [Doc.eval_opt, parameterModifiers, Doc.eval_tag, ite_eq_left (by rfl)]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp only [Doc.eval, hs, typeModifiersReply, markReply, optReply]
  | ok first =>
    by_cases accept : typeModifierLead ctx first = true
    case neg =>
      simp only [typeModifiersReply, hs, ite_eq_right accept]
      unfold typeModifierLead at accept
      simp only [Doc.eval, hs, ite_eq_right accept,
        markReply, optReply]
    simp only [typeModifiersReply, hs, ite_eq_left accept]
    unfold typeModifierLead at accept
    simp only [Doc.eval, hs, ite_eq_left accept,
      incremental_modifier_list]
    cases Read.run grammar src d .modifier_list (ctx.enter .typeParameterModifiers) pos with
    | fail why => cases why <;> rfl
    | hit items next first =>
      cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal with
      | error => simp [hn, markReply, optReply]
      | ok t =>
        cases valid : typeParameterName ctx t <;>
          simp [hn, valid, markReply, optReply, Derivation.append]

theorem typeModifiersReply_some
    (hit : typeModifiersReply src ctx pos d = .hit (some mods) stop tr) :
    (∃ first, Read.run grammar src d .modifier_list (ctx.enter .typeParameterModifiers) pos =
      .hit mods stop first) ∧
    ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes stop .normal = .ok t ∧ typeParameterName ctx t = true := by
  unfold typeModifiersReply at hit
  split at hit
  · contradiction
  split at hit
  case isFalse => cases hit
  generalize hm : Read.run grammar src d .modifier_list (ctx.enter .typeParameterModifiers) pos =
    result at hit
  cases result with
  | fail why => cases why <;> cases hit
  | hit xs q first =>
    dsimp only at hit
    split at hit
    · contradiction
    next t hs =>
      split at hit
      next valid =>
        cases hit
        exact ⟨⟨first, rfl⟩, t, hs, valid⟩
      · contradiction

theorem typeModifiersReply_none (hit : typeModifiersReply src ctx pos d = .hit none stop tr) :
    stop = pos ∧ tr = {} := by
  rw [← eval_typeModifiers (src := src) (extra := fun _ => false) d] at hit
  exact (Doc.eval_opt_none.mp hit).2

end Spec.TypeScript.Full
