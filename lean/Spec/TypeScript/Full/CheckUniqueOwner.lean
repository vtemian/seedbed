import Spec.TypeScript.Full.CheckTypeOperator
import Spec.TypeScript.Full.CheckOperandRun
import Spec.TypeScript.Full.CheckChoice

namespace Spec.TypeScript.Full.TypeOperator

abbrev Answer := ChoiceAnswer .type_operator_check

inductive Owner where
  | localVar | property | field | other

def owner : Kind → Owner
  | .variableDeclaration => .localVar
  | .propertyDeclaration => .field
  | .propertySignature => .property
  | _ => .other

def group : List Ancestor → Option Bool
  | a :: b :: _ =>
    if a.parent.kind == .variableDeclarationList && b.parent.kind == .variableStatement then
      some (a.parent.flags.declarationKind == some .const)
    else none
  | _ => none

def declarator (s : Span) (n : Node) (rest : List Ancestor) : Answer := do
  let key ← n.atRole "name"
  if key.kind != .identifier then return (⟨"binding", by decide⟩, s)
  match group rest with
  | none => return (⟨"variable", by decide⟩, s)
  | some true => none
  | some false => return (⟨"constant", by decide⟩, key.span)

structure Mods where
  isStatic : Bool
  isReadonly : Bool

def empty : Mods := ⟨false,false⟩

def add (seen : Mods) (n : Node) : Mods :=
  ⟨seen.isStatic || n.kind == .staticKeyword,
   seen.isReadonly || n.kind == .readonlyKeyword⟩

def collect (seen : Mods) (xs : List Node) : Mods :=
  ⟨seen.isStatic || xs.any (·.kind == .staticKeyword),
   seen.isReadonly || xs.any (·.kind == .readonlyKeyword)⟩

theorem collect_cons (seen : Mods) (x : Node) (xs : List Node) :
    collect seen (x :: xs) = collect (add seen x) xs := by
  simp only [collect, add, List.any_cons, Bool.or_assoc]

def property (n : Node) (field : Bool) : Answer :=
  let seen := collect empty (n.childrenAt "modifiers")
  if seen.isReadonly && (!field || seen.isStatic) then none
  else (n.atRole "name").map fun key =>
    if field then (⟨"class_property", by decide⟩, key.span)
    else (⟨"property", by decide⟩, key.span)

def check (s : Span) (n : Node) (rest : List Ancestor) : Answer :=
  match owner n.kind with
  | .localVar => declarator s n rest
  | .field => property n true
  | .property => property n false
  | .other => some (⟨"placement", by decide⟩, s)

def outside (s : Span) (path : List Ancestor) : Answer :=
  match path.dropWhile (·.parent.kind == .parenthesizedType) with
  | [] => none
  | a :: xs => check s a.parent xs

theorem outside_cons (s : Span) (a : Ancestor) (xs : List Ancestor) :
    outside s (a :: xs) =
      if a.parent.kind == .parenthesizedType then outside s xs else check s a.parent xs := by
  simp only [outside, List.dropWhile_cons]
  cases a.parent.kind == .parenthesizedType <;> rfl

theorem outside_eq (s : Span) (path : List Ancestor) : uniqueOwner s path = outside s path := by
  unfold uniqueOwner outside
  cases path.dropWhile (·.parent.kind == .parenthesizedType) with
  | nil => rfl
  | cons a xs =>
    simp only [check]
    cases a.parent.kind <;> try rfl
    case variableDeclaration =>
      simp only [owner, declarator]
      cases a.parent.atRole "name" with
      | none => rfl
      | some key =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases key.kind != .identifier with
        | true => rfl
        | false =>
          cases xs with
          | nil => rfl
          | cons first tail =>
            cases tail with
            | nil => rfl
            | cons second rest =>
              simp only [group, bne]
              rcases Bool.eq_false_or_eq_true (first.parent.kind == .variableDeclarationList)
                with a | a <;>
                rcases Bool.eq_false_or_eq_true (second.parent.kind == .variableStatement)
                  with b | b <;>
                rcases Bool.eq_false_or_eq_true (first.parent.flags.declarationKind == some .const)
                  with c | c <;> simp only [a,b,c] <;> rfl
    all_goals
      simp only [owner, property, collect, empty, Bool.false_or, Node.hasModifier]
      rcases Bool.eq_false_or_eq_true
        ((a.parent.childrenAt "modifiers").any (·.kind == .readonlyKeyword)) with r | r <;>
        rcases Bool.eq_false_or_eq_true
          ((a.parent.childrenAt "modifiers").any (·.kind == .staticKeyword)) with t | t <;>
        simp only [r, t] <;> cases a.parent.atRole "name" <;> rfl

def classify (env : CheckEnv) (s : Span) (op : TokenKind) (operand : Node)
    (path : List Ancestor) : Answer :=
  if op == .kwReadonly then
    if operand.kind == .arrayType || operand.kind == .tupleType then none
    else (OperandCheck.tokenAt env s.start).map fun span => (⟨"readonly", by decide⟩, span)
  else if op == .kwUnique then
    if operand.kind == .symbolKeyword then outside s path
    else some (⟨"symbol", by decide⟩, operand.span)
  else none

theorem classifier (env : CheckEnv) (path : List Ancestor) (s : Span) (f : Flags) (op : TokenKind)
    (good : op ∈ [TokenKind.kwKeyof, .kwUnique, .kwReadonly]) (operand : Node) :
    typeOperatorIssue env ⟨.mk s .typeOperator (.token op good (.child operand .nil)) f, path⟩ =
      classify env s op operand path := by
  change (show Answer from do
    if op == .kwReadonly then
      guard (operand.kind != .arrayType && operand.kind != .tupleType)
      let .ok t := Initial.scan env.src s.start .normal env.kind.mode | none
      return (⟨"readonly", by decide⟩, t.span)
    guard (op == .kwUnique)
    if operand.kind != .symbolKeyword then return (⟨"symbol", by decide⟩, operand.span)
    uniqueOwner s path) = classify env s op operand path
  simp only [classify, outside_eq, OperandCheck.tokenAt]
  have opt : op = .kwKeyof ∨ op = .kwUnique ∨ op = .kwReadonly := by simpa using good
  rcases opt with rfl | rfl | rfl
  · rfl
  · rcases Bool.eq_false_or_eq_true (operand.kind == .symbolKeyword) with h | h <;>
      simp only [bne, h] <;> rfl
  · rcases Bool.eq_false_or_eq_true (operand.kind == .arrayType) with a | a <;>
      rcases Bool.eq_false_or_eq_true (operand.kind == .tupleType) with b | b <;>
      simp only [bne, a, b] <;> cases Initial.scan env.src s.start .normal env.kind.mode <;> rfl

theorem off (env : CheckEnv) (path : List Ancestor) (n : Node)
    (hne : n.kind ≠ .typeOperator) : typeOperatorIssue env ⟨n,path⟩ = none := by
  obtain ⟨span,kind,payload,flags⟩ := n
  change kind ≠ .typeOperator at hne
  cases kind <;> first | contradiction | rfl

end Spec.TypeScript.Full.TypeOperator
