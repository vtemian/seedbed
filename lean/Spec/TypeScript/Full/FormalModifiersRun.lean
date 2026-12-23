import Spec.TypeScript.Full.ParameterEval

namespace Spec.TypeScript.Full

open Initial

def formalLead (ctx : Context) (kind : TokenKind) : Bool :=
  ctx.flags.typeProbe || NameRole.ordinary.accepts kind || kind == .leftBracket ||
    kind == .leftBrace || kind == .kwThis || kind == .ellipsis

def formalModifiersReply (src : Source) (ctx : Context) (pos : Nat)
    (groups : Reply (Items Node)) : Reply (Items Node × Token) :=
  match groups with
  | .fail why => .fail why
  | .hit mods q first =>
    match scan src q .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if formalLead ctx t.kind then
        .hit (mods, t) q { first with marks := ⟨.parameter, "modifiers", pos, q⟩ :: first.marks }
      else .fail (.syntaxError (if t.kind == .eof then mods.span.stop else t.span.start))

variable {src : Source} {call : Call Value} {ctx : Context} {pos q : Nat}

theorem eval_formalModifiers :
    eval src call ctx pos formalModifiers =
      formalModifiersReply src ctx pos
        (eval src call (ctx.enter .parameterModifiers) pos (modifierGroups (r := .parameter))) := by
  rw [formalModifiers, eval_tag, ite_eq_left (by rfl), eval, eval, eval_within,
    formalModifiersReply]
  cases eval src call (ctx.enter .parameterModifiers) pos (modifierGroups (r := .parameter)) with
  | fail => rfl
  | hit mods next first =>
    simp only [eval]
    cases scan src next .normal ctx.mode with
    | error => rfl
    | ok t =>
      by_cases accept : formalLead ctx t.kind = true
      · unfold formalLead at accept
        simp only [formalLead, if_pos accept, markReply, Derivation.append, List.append_nil]
      · unfold formalLead at accept
        simp only [formalLead, if_neg accept, markReply]

theorem formalModifiersReply_scan {groups : Reply (Items Node)} {mods : Items Node} {t : Token}
    {first : Derivation} (hit : formalModifiersReply src ctx pos groups = .hit (mods, t) q first) :
    scan src q .normal ctx.mode = .ok t := by
  unfold formalModifiersReply at hit
  split at hit
  · contradiction
  next items next tr =>
    split at hit
    · contradiction
    next token hs =>
      split at hit
      · cases hit
        exact hs
      · contradiction

end Spec.TypeScript.Full
