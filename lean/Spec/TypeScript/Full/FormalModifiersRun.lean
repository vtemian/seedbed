import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ParameterEval

namespace Spec.TypeScript.Full

open Initial

def formalLead (ctx : Context) (kind : TokenKind) : Bool :=
  ctx.flags.typeProbe || NameRole.ordinary.accepts kind || kind == .leftBracket ||
    kind == .leftBrace || kind == .kwThis || kind == .ellipsis

def formalModifiersReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (groups : Reply (Items Node)) : Reply (Items Node × Token) :=
  match groups with
  | .fail why => .fail why
  | .hit mods q first =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if formalLead ctx t.kind then
        .hit (mods, t) q { first with marks := ⟨.parameter, "modifiers", pos, q⟩ :: first.marks }
      else .fail (.syntaxError (if t.kind == .eof then mods.span.stop else t.span.start))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos q : Nat}

theorem eval_formalModifiers :
    Doc.eval src.entry src.bytes call ctx pos formalModifiers =
      formalModifiersReply src ctx pos
        (Doc.eval src.entry src.bytes call (ctx.enter .parameterModifiers) pos (modifierGroups (r := .parameter))) := by
  unfold formalModifiersReply
  rw [formalModifiers, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, Doc.eval_within]
  cases Doc.eval src.entry src.bytes call (ctx.enter .parameterModifiers) pos (modifierGroups (r := .parameter)) with
  | fail => rfl
  | hit mods next first =>
    simp only [Doc.eval]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal with
    | error => rfl
    | ok t =>
      cases accept : formalLead ctx t.kind <;>
        unfold formalLead at accept <;>
        simp only [formalLead, accept, Bool.false_eq_true, ↓reduceIte, markReply, Derivation.append,
          List.append_nil]

theorem formalModifiersReply_scan {groups : Reply (Items Node)} {mods : Items Node} {t : Token}
    {first : Derivation} (hit : formalModifiersReply src ctx pos groups = .hit (mods, t) q first) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok t := by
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
