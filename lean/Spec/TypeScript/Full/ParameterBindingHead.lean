import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ParameterEval

namespace Spec.TypeScript.Full

open Initial

def parameterLookup (ctx : Context) (ordinary deferred : Reply Node) : Reply Node :=
  choiceReply ordinary (if ctx.flags.typeProbe then deferred else .fail .miss)

def parameterLead (ctx : Context) (k : TokenKind) : Bool :=
  ctx.flags.typeProbe || NameRole.ordinary.accepts k ||
    k == .leftBracket || k == .leftBrace || k == .eof

def parameterRequired (ctx : Context) (pos : Nat) (child : Reply Node) : Reply Node :=
  match child with
  | .fail .miss =>
    if ctx.flags.typeProbe then
      .hit (Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)) pos {}
    else .fail (.syntaxError pos)
  | other => other

def parameterReadName (ctx : Context) (dots : Option Node) (pos : Nat) (child : Reply Node) :
    Reply Node :=
  if dots.isSome then parameterRequired ctx pos child else child

def parameterPair (dots : Option Node) (first : Derivation) (child : Reply Node) :
    Reply (Option Node × Node) :=
  match child with
  | .fail why => .fail why
  | .hit name stop last => .hit (dots, name) stop (first.append last)

def parameterReadHead (src : Read.Input) (call : Call Value) (ctx : Context) (pos : Nat)
    (rest : Reply Node) : Reply (Option Node × Node) :=
  match rest with
  | .fail .miss =>
    parameterPair none {} (parameterLookup ctx (call .binding_name ctx pos) (call .private_name ctx pos))
  | .fail why => .fail why
  | .hit dots q first =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if parameterLead ctx t.kind then
        parameterPair (some dots) first (parameterRequired ctx q
          (parameterLookup ctx (call .binding_name ctx q) (call .private_name ctx q)))
      else .fail (.syntaxError t.span.start)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}

theorem eval_parameterLookup :
    Doc.eval src.entry src.bytes call ctx pos parameterName =
      parameterLookup ctx (call .binding_name ctx pos) (call .private_name ctx pos) := by
  rw [parameterName, Doc.eval_choice, Doc.eval_ref, parameterLookup]
  congr 1
  cases probe : ctx.flags.typeProbe with
  | false => simp [Doc.eval, probe]
  | true =>
    cases h : call .private_name ctx pos <;> simp [Doc.eval, probe, h, Derivation.append]

private theorem eval_parameterRequired :
    cutReply pos (Doc.eval src.entry src.bytes call ctx pos requiredBindingName) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if parameterLead ctx t.kind then parameterRequired ctx pos (Doc.eval src.entry src.bytes call ctx pos parameterName)
        else .fail (.syntaxError t.span.start) := by
  rw [requiredBindingName, Doc.eval, Doc.eval, Doc.eval, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases valid : parameterLead ctx t.kind = true
    case neg =>
      unfold parameterLead at valid ⊢
      simp [valid, cutReply]
    unfold parameterLead at valid ⊢
    simp only [ite_eq_left valid, Doc.eval_choice, missingParameterName_result]
    cases Doc.eval src.entry src.bytes call ctx pos parameterName with
    | hit => rfl
    | fail why =>
      cases why
      case miss =>
        cases probe : ctx.flags.typeProbe <;>
          simp [probe, parameterRequired, choiceReply, cutReply, Derivation.append]
      all_goals rfl

theorem eval_parameterReadHead :
    Doc.eval src.entry src.bytes call ctx pos parameterHead =
      parameterReadHead src call ctx pos (call .rest_parameter ctx pos) := by
  rw [parameterHead, Doc.eval_choice, Doc.eval, Doc.eval, Doc.eval_ref, parameterReadHead.eq_def]
  cases call .rest_parameter ctx pos with
  | fail why =>
    cases why
    case miss =>
      simp only [choiceReply, Doc.eval, eval_parameterLookup (src := src)]
      cases parameterLookup ctx (call .binding_name ctx pos) (call .private_name ctx pos) <;> rfl
    all_goals rfl
  | hit dots q tr =>
    simp only [Doc.eval_cut, eval_parameterRequired (src := src), eval_parameterLookup (src := src)]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
    | error => rfl
    | ok t =>
      by_cases good : parameterLead ctx t.kind = true
      case neg => simp [good, choiceReply]
      simp only [ite_eq_left good]
      cases parameterLookup ctx (call .binding_name ctx q) (call .private_name ctx q) with
      | hit => rfl
      | fail why =>
        cases why
        case miss =>
          cases probe : ctx.flags.typeProbe <;>
            simp [parameterRequired, parameterPair, choiceReply, probe, Derivation.append]
        all_goals rfl

end Spec.TypeScript.Full
