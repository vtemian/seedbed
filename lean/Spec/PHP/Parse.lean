import Spec.PHP.Initial

namespace Spec.PHP.Initial

inductive Expected where
  | statement
  | integer
  | operatorOrEnd
  deriving DecidableEq, Repr

inductive Error where
  | unsupported
  | unexpected (expected : Expected) (found : Token)
  deriving DecidableEq, Repr

abbrev SumLeft := Option (Expression × Nat)
abbrev ProductLeft := Option (Product × Nat)

def productOf (left : ProductLeft) (i : Nat) : Product :=
  match left with
  | none => .number i
  | some (p, op) => .times p op i

def expressionOf (left : SumLeft) (p : Product) : Expression :=
  match left with
  | none => .term p
  | some (e, op) => .add e op p

inductive Phase where
  | top
  | operand (start stop : Nat) (sum : SumLeft) (product : ProductLeft)
  | value (start stop : Nat) (sum : SumLeft) (product : Product)
  deriving DecidableEq, Repr

def Phase.expected : Phase → Expected
  | .top => .statement
  | .operand .. => .integer
  | .value .. => .operatorOrEnd

structure State where
  done : List Statement
  phase : Phase
  deriving DecidableEq, Repr

def advance (s : State) (t : Token) : Except Error State :=
  let bad : Except Error State := .error (.unexpected s.phase.expected t)
  match s.phase with
  | .top =>
    match t.kind with
    | .html => .ok ⟨s.done ++ [.html t.start t.stop], .top⟩
    | .semicolon => .ok ⟨s.done ++ [.empty t.start t.stop], .top⟩
    | .echo => .ok ⟨s.done, .operand t.start t.stop none none⟩
    | _ => bad
  | .operand i j l p =>
    if t.kind = .integer ∧ t.stop = t.start + 1 then
      .ok ⟨s.done, .value i j l (productOf p t.start)⟩
    else bad
  | .value i j l p =>
    match t.kind with
    | .semicolon => .ok ⟨s.done ++ [.echo i j (expressionOf l p) t.start t.stop], .top⟩
    | .plus =>
      if t.stop = t.start + 1 then
        .ok ⟨s.done, .operand i j (some (expressionOf l p, t.start)) none⟩
      else bad
    | .star =>
      if t.stop = t.start + 1 then .ok ⟨s.done, .operand i j l (some (p, t.start))⟩
      else bad
    | _ => bad

def eof (endPos : Nat) : Token := ⟨.eof, endPos, endPos⟩

def finish (s : State) (endPos : Nat) : Except Error (List Statement) :=
  if s.phase = .top then .ok s.done
  else .error (.unexpected s.phase.expected (eof endPos))

def run (endPos : Nat) (s : State) : List Token → Except Error (List Statement)
  | [] => .error (.unexpected s.phase.expected (eof endPos))
  | t :: ts =>
    if t = eof endPos ∧ ts = [] then finish s endPos
    else (advance s t).bind fun next => run endPos next ts

def parse (src : Source) : Except Error (List Statement) :=
  match (scan src 0 false).map (·.filterMap terminal) with
  | none => .error .unsupported
  | some ts => run src.length ⟨[], .top⟩ ts

end Spec.PHP.Initial
