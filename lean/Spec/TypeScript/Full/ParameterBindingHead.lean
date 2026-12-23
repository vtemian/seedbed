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

def parameterReadHead (src : Source) (call : Call Value) (ctx : Context) (pos : Nat)
    (rest : Reply Node) : Reply (Option Node × Node) :=
  match rest with
  | .fail .miss =>
    parameterPair none {} (parameterLookup ctx (call .binding_name ctx pos) (call .private_name ctx pos))
  | .fail why => .fail why
  | .hit dots q first =>
    match scan src q .normal ctx.mode with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if parameterLead ctx t.kind then
        parameterPair (some dots) first (parameterRequired ctx q
          (parameterLookup ctx (call .binding_name ctx q) (call .private_name ctx q)))
      else .fail (.syntaxError t.span.start)

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat}

theorem eval_parameterLookup :
    eval src call ctx pos parameterName =
      parameterLookup ctx (call .binding_name ctx pos) (call .private_name ctx pos) := by
  rw [parameterName, eval_choice, eval_ref, parameterLookup]
  congr 1
  cases probe : ctx.flags.typeProbe with
  | false => simp [eval, probe]
  | true =>
    cases h : call .private_name ctx pos <;> simp [eval, probe, h, Derivation.append]

private theorem eval_parameterRequired :
    cutReply pos (eval src call ctx pos requiredBindingName) =
      match scan src pos .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if parameterLead ctx t.kind then parameterRequired ctx pos (eval src call ctx pos parameterName)
        else .fail (.syntaxError t.span.start) := by
  rw [requiredBindingName, eval, eval, eval, eval]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases valid : parameterLead ctx t.kind = true
    case neg =>
      unfold parameterLead at valid ⊢
      simp [valid, cutReply]
    unfold parameterLead at valid ⊢
    simp only [ite_eq_left valid, eval_choice, missingParameterName_result]
    cases eval src call ctx pos parameterName with
    | hit => rfl
    | fail why =>
      cases why
      case miss =>
        cases probe : ctx.flags.typeProbe <;>
          simp [probe, parameterRequired, choiceReply, cutReply, Derivation.append]
      all_goals rfl

theorem eval_parameterReadHead :
    eval src call ctx pos parameterHead =
      parameterReadHead src call ctx pos (call .rest_parameter ctx pos) := by
  rw [parameterHead, eval_choice, eval, eval, eval_ref, parameterReadHead.eq_def]
  cases call .rest_parameter ctx pos with
  | fail why =>
    cases why
    case miss =>
      simp only [choiceReply, eval, eval_parameterLookup]
      cases parameterLookup ctx (call .binding_name ctx pos) (call .private_name ctx pos) <;> rfl
    all_goals rfl
  | hit dots q tr =>
    simp only [eval_cut, eval_parameterRequired, eval_parameterLookup]
    cases scan src q .normal ctx.mode with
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
