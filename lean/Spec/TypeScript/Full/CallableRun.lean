import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallableTailRun

namespace Spec.TypeScript.Full

open Initial

inductive CallableOrigin where
  | function
  | construct (modifier : Option Token) (keyword : Token)

def CallableOrigin.afterPrefix (origin : CallableOrigin) (types : Option Delimited) : Bool :=
  match origin with
  | .function => types.isSome
  | .construct .. => true

def CallableOrigin.anchor (origin : CallableOrigin) (next : Nat) : Nat :=
  match origin with
  | .function => next
  | .construct _ kw => kw.span.stop

def CallableOrigin.owner : CallableOrigin → Rule
  | .function => .function_type
  | .construct .. => .constructor_type

def CallableOrigin.label (origin : CallableOrigin) (types : Option Delimited) : String :=
  match origin with
  | .function => if types.isSome then "generic" else "parenthesized"
  | .construct m _ => if m.isSome then "abstract" else "new"

def CallableOrigin.build (origin : CallableOrigin) (ctx : Context) (pos : Nat)
    (types : Option Delimited) (ps : Delimited) (result : Node) : Node :=
  match origin with
  | .function => Node.functionType ctx types ps result
  | .construct m kw => Node.constructorType ctx pos m kw types ps result

def callableFinish (ctx : Context) (pos next : Nat) (origin : CallableOrigin)
    (types : Option Delimited) (first : Derivation) (ps : Delimited) (child : Reply Node) :
    Reply Node :=
  match cutReply (origin.anchor next) child with
  | .fail why => .fail why
  | .hit value stop last =>
    .hit (origin.build ctx pos types ps value) stop
      ⟨first.tokens ++ last.tokens, ⟨origin.owner, origin.label types, pos, stop⟩ ::
        (first.marks ++ last.marks)⟩

def callableAfterParameters (src : Read.Input) (ctx : Context) (pos next : Nat)
    (call : Call Value) (origin : CallableOrigin) (types : Option Delimited) (first : Derivation)
    (child : Reply Delimited) : Reply Node :=
  match cutReply (origin.anchor next) child with
  | .fail why => .fail why
  | .hit ps q tr =>
    callableFinish ctx pos next origin types (first.append tr) ps (callableResultReply src ctx q call)

def callableRun (src : Read.Input) (ctx : Context) (pos next : Nat) (call : Call Value)
    (origin : CallableOrigin) (types : Option Delimited) (first : Derivation) : Reply Node :=
  callableAfterParameters src ctx pos next call origin types first
    (callableParametersReply src ctx next (origin.afterPrefix types) call)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos next : Nat}
  {origin : CallableOrigin} {types : Option Delimited} {first : Derivation}

theorem callableRun_eval (r : Rule) :
    callableRun src ctx pos next call origin types first =
      match cutReply (origin.anchor next)
          (Doc.eval src.entry src.bytes call ctx next (callableTail (r := r) (origin.afterPrefix types))) with
      | .fail why => .fail why
      | .hit (ps, value) stop last =>
        .hit (origin.build ctx pos types ps value) stop
          ⟨first.tokens ++ last.tokens, ⟨origin.owner, origin.label types, pos, stop⟩ ::
            (first.marks ++ last.marks)⟩ := by
  rw [eval_callableTail (src := src), callableTailReply, callableRun, callableAfterParameters]
  cases callableParametersReply src ctx next (origin.afterPrefix types) call with
  | fail why => cases why <;> rfl
  | hit ps q tr =>
    simp only [bindReply, cutReply, callableFinish]
    cases callableResultReply src ctx q call with
    | fail why => cases why <;> rfl
    | hit => simp [Derivation.append]

theorem callableRun_committed :
    callableRun src ctx pos next call origin types first ≠ .fail .miss := by
  rw [callableRun_eval origin.owner]
  cases Doc.eval src.entry src.bytes call ctx next (callableTail (r := origin.owner) (origin.afterPrefix types)) with
  | fail why => cases why <;> simp [cutReply]
  | hit pair =>
    obtain ⟨_, _⟩ := pair
    simp [cutReply]

theorem callable_choice {a b : Reply Node} (committed : a ≠ .fail .miss) :
    choiceReply a b = a := by
  cases a with
  | hit => rfl
  | fail why => cases why <;> first | rfl | exact False.elim (committed rfl)

end Spec.TypeScript.Full
