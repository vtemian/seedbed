import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Combinators
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def typeParamTrace (label : String) (pos : Nat) (token : Token) (stop : Nat)
    (last : Derivation) : Derivation :=
  ⟨token :: last.tokens, ⟨.type_parameter, label, pos, stop⟩ :: last.marks⟩

def typeParamToken {α : Type} (f : Node → α) (label : String) (pos : Nat) (token : Token)
    (child : Reply Node) : Reply α :=
  match child with
  | .fail .miss => .fail (.syntaxError token.span.stop)
  | .fail why => .fail why
  | .hit n stop tr => .hit (f n) stop (typeParamTrace label pos token stop tr)

def typeParamTyped (label : String) (pos : Nat) (token : Token)
    (child : Reply Node) (next : Node → Nat → Reply Node) : Reply Node :=
  match child with
  | .fail .miss => .fail (.syntaxError token.span.stop)
  | .fail why => .fail why
  | .hit n stop tr => prependReply (typeParamTrace label pos token stop tr) (next n stop)

theorem bind_typeParamToken {α : Type} (f : Node → α) (label : String) (pos : Nat) (token : Token)
    (child : Reply Node) (next : α → Nat → Reply Node) :
    bindReply (typeParamToken f label pos token child) next =
      typeParamTyped label pos token child (fun n => next (f n)) := by
  cases child with
  | fail why => cases why <;> rfl
  | hit n stop tr =>
    simp only [typeParamToken, bindReply, typeParamTyped]
    cases next (f n) stop <;> rfl

def parameterDefaultReply (src : Read.Input) (ctx : Context) (pos : Nat) (read : Nat → Reply Node) :
    Reply (Option Node) :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .equal then typeParamToken some "default" pos t (read t.span.stop)
    else .hit none pos {}

theorem eval_opt_parameterDefault {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} :
    Doc.eval src.entry src.bytes call ctx pos (opt parameterDefault) =
      parameterDefaultReply src ctx pos (call .type ctx) := by
  rw [Doc.eval_opt, parameterDefault, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, tok, Doc.eval,
    parameterDefaultReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .equal
    case neg => simp [hk, markReply, optReply]
    have ne : t.kind ≠ .eof := by rw [hk]; decide
    simp only [ite_eq_left (And.intro hk ne), ite_eq_left hk]
    rw [Doc.eval_cut, Doc.eval_ref]
    cases call .type ctx t.span.stop with
    | fail why => cases why <;> rfl
    | hit => rfl

end Spec.TypeScript.Full
