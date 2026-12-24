import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.FormalModifiersRun
import Spec.TypeScript.Full.ModifierGroupRun
import Spec.TypeScript.Full.ParameterBindingRun

namespace Spec.TypeScript.Full

open Initial

def parameterAfterThis (src : Read.Input) (call : Call Value) (ctx : Context) (pos : Nat)
    (front : Option (Items Node)) (child : Reply Node) : Reply Node :=
  match child with
  | .fail .miss =>
    parameterBindingReply front (Doc.eval src.entry src.bytes call (ctx.enter .parameterBinding) pos bindingParameter)
  | .fail why => .fail why
  | .hit bare stop tr =>
    match front with
    | none => markReply .parameter "this" pos (.hit bare stop tr)
    | some mods =>
      if ctx.flags.typeProbe then
        markReply .parameter "this" pos (.hit (applyParameterModifiers mods bare) stop tr)
      else .fail (.syntaxError mods.span.start)

def parameterStart (src : Read.Input) (call : Call Value) (ctx : Context) (pos : Nat)
    (front : Option (Items Node)) : Reply Node :=
  parameterAfterThis src call ctx pos front (call .this_parameter ctx pos)

def parameterAfterGroups (src : Read.Input) (call : Call Value) (ctx : Context) (pos : Nat)
    (groups : Reply (Items Node)) : Reply Node :=
  match formalModifiersReply src ctx pos groups with
  | .fail .miss => parameterStart src call ctx pos none
  | .fail why => .fail why
  | .hit (mods, _) q first => prependReply first (parameterStart src call ctx q (some mods))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {t : Token}
  {extra : Rule → Bool}

private def ThisLead (kind : TokenKind) : Reply Node → Prop
  | .hit _ _ _ => kind = .kwThis
  | .fail .miss => kind ≠ .kwThis
  | .fail _ => True

private theorem this_lead (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    ThisLead t.kind (Read.run (incremental extra) src d .this_parameter ctx pos) := by
  cases d with
  | zero => exact True.intro
  | succ d =>
    cases on : extra .this_parameter with
    | false =>
      rw [Read.incremental_pending rfl on, ite_eq_right (Nat.succ_ne_zero _)]
      exact True.intro
    | true =>
      rw [run_incremental_this_parameter d on, thisParameterReply, hs]
      by_cases hk : t.kind = .kwThis
      · simp only [ite_eq_left hk, thisParameterFinish]
        cases Read.run (incremental extra) src d .annotation ctx t.span.stop with
        | hit => exact hk
        | fail why => cases why <;> first | exact hk | exact True.intro
      · simp only [ite_eq_right hk]
        exact hk

private theorem parameterStart_none :
    parameterStart src call ctx pos none = Doc.eval src.entry src.bytes call ctx pos parameterBody := by
  rw [parameterStart, parameterBody_result]
  cases call .this_parameter ctx pos with
  | hit => rfl
  | fail why =>
    cases why <;> try rfl
    simp only [parameterAfterThis]
    cases Doc.eval src.entry src.bytes call (ctx.enter .parameterBinding) pos bindingParameter <;> rfl

private def modifiedParameter (ctx : Context) (mods : Items Node) (t : Token) (body : Reply Node) :
    Reply Node :=
  match body with
  | .fail why => .fail why
  | .hit bare stop tr =>
    match modifierIssue ctx (some (mods, t), bare) with
    | some p => .fail (.syntaxError p)
    | none => .hit (applyParameterModifiers mods bare) stop tr

private theorem parameterStart_some (mods : Items Node) (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    parameterStart src (Read.run (incremental extra) src d) ctx pos (some mods) =
      modifiedParameter ctx mods t (Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos parameterBody) := by
  have lead := this_lead (extra := extra) (d := d) hs
  rw [parameterStart, parameterBody_result]
  generalize Read.run (incremental extra) src d .this_parameter ctx pos = child at lead ⊢
  cases child with
  | hit =>
    change t.kind = .kwThis at lead
    cases probe : ctx.flags.typeProbe <;>
      simp [parameterAfterThis, choiceReply, markReply, modifiedParameter, modifierIssue, lead, probe]
  | fail why =>
    cases why <;> try rfl
    change t.kind ≠ .kwThis at lead
    simp only [parameterAfterThis]
    cases Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) (ctx.enter .parameterBinding) pos bindingParameter
      <;> simp [choiceReply, markReply, modifiedParameter, modifierIssue,
        parameterBindingReply, lead]

theorem eval_parameter :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos parameter =
      parameterAfterGroups src (Read.run (incremental extra) src d) ctx pos
        (modifierGroupsReply src d extra (ctx.enter .parameterModifiers) pos) := by
  rw [parameter, Doc.eval, Doc.eval, Doc.eval, Doc.eval_opt, eval_formalModifiers (src := src), eval_modifierGroups (src := src),
    parameterAfterGroups]
  cases front : formalModifiersReply src ctx pos
      (modifierGroupsReply src d extra (ctx.enter .parameterModifiers) pos) with
  | fail why =>
    cases why <;> try rfl
    simp only [optReply]
    rw [parameterStart_none]
    cases Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos parameterBody <;> rfl
  | hit pair q first =>
    obtain ⟨mods, t⟩ := pair
    simp only [optReply]
    rw [parameterStart_some mods (formalModifiersReply_scan front)]
    cases Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx q parameterBody with
    | fail => rfl
    | hit bare stop tr =>
      simp only [modifiedParameter, prependReply]
      cases modifierIssue ctx (some (mods, t), bare) <;> rfl

theorem run_incremental_parameter (d : Nat) (on : extra .parameter = true) :
    Read.run (incremental extra) src (d + 1) .parameter ctx pos =
      parameterAfterGroups src (Read.run (incremental extra) src d) ctx pos
        (modifierGroupsReply src d extra (ctx.enter .parameterModifiers) pos) := by
  rw [Read.incremental_step (body := parameter) on rfl (by decide), Read.eval]
  exact eval_parameter (src := src) (extra := extra) (d := d)

end Spec.TypeScript.Full
