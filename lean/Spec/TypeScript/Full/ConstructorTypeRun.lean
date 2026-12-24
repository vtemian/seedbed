import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadWords
import Spec.TypeScript.Full.CallableRun
import Spec.TypeScript.Full.TypeKeywordEval

namespace Spec.TypeScript.Full

open Initial

def constructorAfterTypes (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (modifier : Option Token) (kw : Token) (child : Reply Delimited) : Reply Node :=
  match cutReply kw.span.stop (optReply kw.span.stop child) with
  | .fail why => .fail why
  | .hit types next first =>
    callableRun src ctx pos next call (.construct modifier kw) types
      ⟨modifier.toList ++ kw :: first.tokens, first.marks⟩

def constructorKeyword (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (modifier : Option Token) (kw : Token) : Reply Node :=
  if !ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced) then
    .fail (.syntaxError kw.span.start)
  else constructorAfterTypes src ctx pos call modifier kw (call .type_parameters ctx kw.span.stop)

def abstractConstructor (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (first : Token) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes first.span.stop .normal with
  | .error _ => .fail .miss
  | .ok kw =>
    if kw.kind = .kwNew then
      if !ctx.flags.typeProbe && (first.flags.fixed || first.flags.braced) then
        .fail (.syntaxError first.span.start)
      else constructorKeyword src ctx pos call (some first) kw
    else .fail .miss

def constructorTypeReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) :
    Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwNew then constructorKeyword src ctx pos call none t
    else if t.kind = .kwAbstract then abstractConstructor src ctx pos call t
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}
  {modifier : Option Token} {kw : Token}

theorem constructorKeyword_committed :
    constructorKeyword src ctx pos call modifier kw ≠ .fail .miss := by
  rw [constructorKeyword]
  split
  · simp
  rw [constructorAfterTypes]
  cases optReply kw.span.stop (call .type_parameters ctx kw.span.stop) with
  | fail why => cases why <;> simp [cutReply]
  | hit => exact callableRun_committed

private theorem constructorPart_read {next : Nat}
    (label : Alternative .constructor_type) (head : Body .constructor_type (Option Token))
    (active : enabled .constructor_type label ctx = true)
    (labelName : label.val = (if modifier.isSome then "abstract" else "new"))
    (front : Doc.eval src.entry src.bytes call ctx pos head = .hit modifier next {tokens := modifier.toList})
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes next .normal = .ok kw) (hk : kw.kind = .kwNew) :
    Doc.eval src.entry src.bytes call ctx pos (constructorPart label head) =
      constructorKeyword src ctx pos call modifier kw := by
  rw [constructorPart, Doc.eval_tag, ite_eq_left active, Doc.eval_mapWithContext, Doc.eval, Doc.eval_here]
  dsimp only
  rw [Doc.eval, front]
  dsimp only
  rw [Doc.eval, Read.eval_typeKeyword (src := src) .kwNew (by decide), hs, constructorKeyword]
  simp only [ite_eq_left hk]
  by_cases escaped : (!ctx.flags.typeProbe && (kw.flags.fixed || kw.flags.braced)) = true
  · simp only [ite_eq_left escaped, markReply]
  simp only [ite_eq_right escaped, Doc.eval_cut, constructorAfterTypes]
  rw [Doc.eval, Doc.eval_opt, Doc.eval_ref]
  cases optReply kw.span.stop (call .type_parameters ctx kw.span.stop) with
  | fail why => cases why <;> rfl
  | hit types next first =>
    dsimp only [cutReply]
    rw [callableRun_eval .constructor_type]
    simp only [CallableOrigin.afterPrefix, CallableOrigin.anchor]
    cases Doc.eval src.entry src.bytes call ctx next (callableTail (r := .constructor_type) true) with
    | fail why => cases why <;> rfl
    | hit pair =>
      obtain ⟨ps, value⟩ := pair
      simp [cutReply, markReply, CallableOrigin.build, CallableOrigin.owner, CallableOrigin.label,
        Derivation.append, labelName]

private theorem abstract_failure {why : Failure}
    (reject : Doc.eval src.entry src.bytes call ctx pos abstractModifier = .fail why) :
    Doc.eval src.entry src.bytes call ctx pos (constructorPart ⟨"abstract", by decide⟩ abstractModifier) =
      .fail why := by
  rw [constructorPart, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, Doc.eval_here]
  dsimp only
  rw [Doc.eval, reject]
  rfl

private theorem abstract_pair {first t : Token}
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok first) (head : first.kind = .kwAbstract)
    (hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes first.span.stop .normal = .ok t) (newKey : t.kind = .kwNew) :
    Doc.eval src.entry src.bytes call ctx pos abstractModifier =
      if !ctx.flags.typeProbe && (first.flags.fixed || first.flags.braced) then
        .fail (.syntaxError first.span.start)
      else .hit (some first) first.span.stop {tokens := [first]} := by
  have seen : Doc.eval (owner := .constructor_type) src.entry src.bytes call ctx pos
      (.look (.seq (tok .kwAbstract) (tok .kwNew))) = .hit () pos {} := by
    simp [Doc.eval, tok, hs, hn, head, newKey]
  rw [abstractModifier, Doc.eval, Doc.eval, seen]
  dsimp only
  rw [Read.eval_typeKeyword (src := src) .kwAbstract (by decide), hs]
  simp only [ite_eq_left head]
  cases (!ctx.flags.typeProbe && (first.flags.fixed || first.flags.braced)) <;> rfl

private theorem eval_abstractConstructor {first : Token}
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok first) :
    Doc.eval src.entry src.bytes call ctx pos (constructorPart ⟨"abstract", by decide⟩ abstractModifier) =
      if first.kind = .kwAbstract then abstractConstructor src ctx pos call first
      else .fail .miss := by
  by_cases head : first.kind = .kwAbstract
  case neg =>
    rw [ite_eq_right head]
    apply abstract_failure
    simp [abstractModifier, Doc.eval, tok, hs, head, Failure.speculate]
  rw [ite_eq_left head, abstractConstructor]
  cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes first.span.stop .normal with
  | error =>
    apply abstract_failure
    simp [abstractModifier, Doc.eval, tok, hs, hn, head, Failure.speculate]
  | ok t =>
    by_cases newKey : t.kind = .kwNew
    case neg =>
      simp only [ite_eq_right newKey]
      apply abstract_failure
      simp [abstractModifier, Doc.eval, tok, hs, hn, head, newKey, Failure.speculate]
    simp only [ite_eq_left newKey]
    have pair := abstract_pair (call := call) hs head hn newKey
    by_cases escaped : (!ctx.flags.typeProbe && (first.flags.fixed || first.flags.braced)) = true
    · rw [ite_eq_left escaped] at pair ⊢
      exact abstract_failure pair
    rw [ite_eq_right escaped] at pair ⊢
    exact constructorPart_read (modifier := some first) ⟨"abstract", by decide⟩ abstractModifier
      rfl rfl pair hn newKey

private theorem eval_plainConstructor :
    Doc.eval src.entry src.bytes call ctx pos (constructorPart ⟨"new", by decide⟩ (.map (fun _ => none) .here)) =
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .kwNew then constructorKeyword src ctx pos call none t else .fail .miss := by
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    rw [constructorPart, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext]
    simp [Doc.eval, typeKeyword, tok, hs, markReply]
  | ok t =>
    by_cases hk : t.kind = .kwNew
    · simp only [ite_eq_left hk]
      refine constructorPart_read (modifier := none) ⟨"new", by decide⟩
        (.map (fun _ => none) .here) rfl rfl ?_ hs hk
      simp [Doc.eval]
    simp only [ite_eq_right hk]
    rw [constructorPart, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_mapWithContext]
    simp [Doc.eval, typeKeyword, tok, hs, hk, markReply]

theorem eval_constructorTypeReply :
    Doc.eval src.entry src.bytes call ctx pos constructorType = constructorTypeReply src ctx pos call := by
  rw [constructorType, Doc.eval_choice, eval_plainConstructor (src := src), constructorTypeReply]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .kwNew
    · simp only [ite_eq_left hk]
      exact callable_choice constructorKeyword_committed
    simp only [ite_eq_right hk, choiceReply]
    exact eval_abstractConstructor (src := src) hs

theorem run_incremental_constructor_type (d : Nat) (on : extra .constructor_type = true) :
    Read.run (incremental extra) src (d + 1) .constructor_type ctx pos =
      constructorTypeReply src ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := constructorType) on rfl (by decide), Read.eval]
  exact eval_constructorTypeReply (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
