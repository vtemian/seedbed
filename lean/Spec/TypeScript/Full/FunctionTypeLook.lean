import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.FunctionTypeEval
import Spec.TypeScript.Lookahead

namespace Spec.TypeScript.Full

open Initial

def functionSuffixKind (k : TokenKind) : Bool :=
  k == .colon || k == .comma || k == .question || k == .equal

def functionSuffixAhead (src : Read.Input) (ctx : Context) (pos : Nat) : Bool :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t =>
    if functionSuffixKind t.kind then true
    else if t.kind = .rightParen then
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
      | .error _ => false
      | .ok next => next.kind == .arrow
    else false

def functionAfterBinding (src : Read.Input) (ctx : Context) (child : Reply Node) : Option Failure :=
  match child with
  | .fail why => some why.speculate
  | .hit n pos _ =>
    if completeParameterName ctx n && functionSuffixAhead src ctx pos then none else some .miss

def functionNameIssue (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) :
    Option Failure :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => some .miss
  | .ok t =>
    if t.kind = .kwThis then
      if functionSuffixAhead src ctx t.span.stop then none else some .miss
    else functionAfterBinding src ctx (call .binding_name ctx pos)

def functionAfterModifiers (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (mods : Reply (Items Node)) : Option Failure :=
  match optReply pos mods with
  | .fail why => some why.speculate
  | .hit _ next _ => functionNameIssue src ctx next call

def functionFirstIssue (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) :
    Option Failure :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => some .miss
  | .ok t =>
    if t.kind = .rightParen ∨ t.kind = .ellipsis then none
    else functionAfterModifiers src ctx pos call (call .modifier_list (ctx.enter .typeProbe) pos)

def functionTypeIssue (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) :
    Option Failure :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => some .miss
  | .ok left =>
    if left.kind = .leftParen then functionFirstIssue src ctx left.span.stop call
    else some .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat}

private def issueReply (start : Nat) : Option Failure → Reply Unit
  | none => .hit () start {}
  | some why => .fail why

private theorem look_hit {α β : Type} (start : Nat) (x : α) (next : Nat)
    (tr : Derivation) (rest : α → Nat → Reply β) :
    lookReply start (bindReply (.hit x next tr) rest) = lookReply start (rest x next) := by
  cases h : rest x next <;> simp [bindReply, h, lookReply]

private theorem look_functionSuffix (start : Nat) :
    lookReply start (Doc.eval src.entry src.bytes call ctx pos functionParameterSuffix) =
      if functionSuffixAhead src ctx pos then .hit () start {} else .fail .miss := by
  unfold functionParameterSuffix functionSuffixAhead
  dsimp only
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [Doc.eval, hs, lookReply, Failure.speculate]
  | ok t =>
    rw [Doc.eval_choice, Doc.peek_guard _ hs]
    unfold functionSuffixKind
    by_cases suffix : (t.kind == .colon || t.kind == .comma ||
        t.kind == .question || t.kind == .equal) = true
    · simp only [ite_eq_left suffix]; rfl
    simp only [ite_eq_right suffix, choiceReply]
    by_cases close : t.kind = .rightParen
    case neg => simp [Doc.eval, tok, hs, close, lookReply, Failure.speculate]
    cases hn : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes t.span.stop .normal with
    | error => simp [Doc.eval, tok, hs, close, hn, lookReply, Failure.speculate]
    | ok next =>
      by_cases arrow : next.kind = .arrow <;>
        simp [Doc.eval, tok, hs, close, hn, arrow, lookReply, Failure.speculate]

private theorem look_functionName (start : Nat) :
    lookReply start (bindReply (Doc.eval src.entry src.bytes call ctx pos functionParameterName)
      (fun _ q => Doc.eval src.entry src.bytes call ctx q functionParameterSuffix)) =
        issueReply start (functionNameIssue src ctx pos call) := by
  rw [functionNameIssue]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [functionParameterName, tok, Doc.eval, hs, bindReply, lookReply, issueReply, Failure.speculate]
  | ok t =>
    rw [functionParameterName_result hs]
    by_cases thisName : t.kind = .kwThis
    · simp only [ite_eq_left thisName, look_hit, look_functionSuffix]
      cases functionSuffixAhead src ctx t.span.stop <;> rfl
    simp only [ite_eq_right thisName, functionAfterBinding]
    cases call .binding_name ctx pos with
    | fail => rfl
    | hit n q tr =>
      dsimp only
      cases completeParameterName ctx n with
      | false => rfl
      | true =>
        simp only [↓reduceIte, look_hit, look_functionSuffix, Bool.true_and]
        cases functionSuffixAhead src ctx q <;> rfl

private theorem look_functionFirst (start : Nat) :
    lookReply start (Doc.eval src.entry src.bytes call ctx pos functionParameterStart) =
      issueReply start (functionFirstIssue src ctx pos call) := by
  rw [functionFirstIssue]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [functionParameterStart, Doc.eval, hs, lookReply, issueReply, Failure.speculate]
  | ok t =>
    rw [functionParameterStart_result hs]
    by_cases immediate : t.kind = .rightParen ∨ t.kind = .ellipsis
    · simp only [ite_eq_left immediate]; rfl
    simp only [ite_eq_right immediate, functionAfterModifiers]
    cases optReply pos (call .modifier_list (ctx.enter .typeProbe) pos) with
    | fail => rfl
    | hit =>
      rw [look_hit]
      exact look_functionName start

theorem eval_functionTypeAhead :
    Doc.eval src.entry src.bytes call ctx pos functionTypeAhead =
      match functionTypeIssue src ctx pos call with
      | none => .hit () pos {}
      | some why => .fail why := by
  change Doc.eval src.entry src.bytes call ctx pos functionTypeAhead = issueReply pos (functionTypeIssue src ctx pos call)
  rw [functionTypeAhead, Doc.eval_look, Doc.eval, tok, Doc.eval, functionTypeIssue]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok left =>
    by_cases opening : left.kind = .leftParen
    case neg => simp [opening, lookReply, issueReply, Failure.speculate]
    have ne : left.kind ≠ .eof := by rw [opening]; decide
    simp only [ite_eq_left (And.intro opening ne), ite_eq_left opening]
    rw [← look_functionFirst (call := call)]
    cases Doc.eval src.entry src.bytes call ctx left.span.stop functionParameterStart <;> rfl

end Spec.TypeScript.Full
