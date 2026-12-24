import Spec.TypeScript.Full.FileSelection
import Spec.TypeScript.Full.HintDot

namespace Spec.TypeScript.Full

open Initial

namespace FileSignal

inductive Tag where
  | plain | identifier | thisName | metaName | deferName | external | exportable | ambient
  | declareWord | exportWord
  deriving DecidableEq

structure Flow (α : Type) where
  «meta» : Option α
  possible : Bool
  ts : ImportHints
  tsx : ImportHints

structure Row (α : Type) where
  tree : Flow α
  tail : Flow α
  tag : Tag
  active : Bool
  passes : Bool
  accepts : Bool
  explicit : Bool

def Flow.empty {α : Type} : Flow α := ⟨none, false, {}, {}⟩

def Flow.join {α : Type} (a b : Flow α) : Flow α :=
  ⟨a.meta <|> b.meta, a.possible || b.possible, a.ts.merge b.ts, a.tsx.merge b.tsx⟩

theorem Flow.join_assoc {α : Type} (a b c : Flow α) :
    (a.join b).join c = a.join (b.join c) := by
  simp only [join, ImportHints.merge_assoc]
  obtain ⟨x, p, _, _⟩ := a
  cases x <;> cases p <;> rfl

theorem Flow.empty_join {α : Type} (x : Flow α) : empty.join x = x := rfl

theorem Flow.join_empty {α : Type} (x : Flow α) : x.join empty = x := by
  obtain ⟨x, p, ts, tsx⟩ := x
  cases x <;> cases p <;> simp [join, empty, ImportHints.merge]

def Tag.isName : Tag → Bool
  | .identifier | .thisName | .metaName | .deferName => true
  | _ => false

def Row.child {α : Type} (r : Row α) : Flow α :=
  { r.tree with possible := r.passes && r.tree.possible }
def Row.masked {α : Type} (r : Row α) : Flow α :=
  { r.tree with possible := r.passes && !r.tag.isName && r.tree.possible }
def Row.hidden {α : Type} (r : Row α) : Flow α := { r.tree with possible := false }

def tag (src : Source) (n : Node) : Tag :=
  match n.kind with
  | .identifier =>
    let word := replayName src n.span.start n.span.stop
    if word == some (ascii "this") then .thisName
    else if word == some (ascii "meta") then .metaName
    else if word == some (ascii "defer") then .deferName else .identifier
  | .variableStatement | .classDeclaration | .functionDeclaration => .ambient
  | .moduleDeclaration | .enumDeclaration | .typeAliasDeclaration
  | .interfaceDeclaration | .importEqualsDeclaration => .exportable
  | .externalModuleReference => .external
  | .declareKeyword => .declareWord
  | .exportKeyword => .exportWord
  | _ => .plain

def «meta» (src : Source) (n : Node) : Option (Option Node) :=
  (n.preorder.find? (Node.isImportMeta src)).map some

def imports (src : Source) (mode : Mode) (xs : List Node) : ImportHints :=
  xs.foldl (fun h n => h.merge (n.importHints src mode)) {}

theorem imports_append (src : Source) (mode : Mode) (xs ys : List Node) :
    imports src mode (xs ++ ys) = (imports src mode xs).merge (imports src mode ys) :=
  hint_direct_append src mode xs ys

theorem imports_cons (src : Source) (mode : Mode) (n : Node) (xs : List Node) :
    imports src mode (n :: xs) = (n.importHints src mode).merge (imports src mode xs) :=
  imports_append src mode [n] xs

def fields (src : Source) (k : Kind) (xs : List (String × Node)) : Flow (Option Node) :=
  ⟨((xs.flatMap fun p => p.2.preorder).find? (Node.isImportMeta src)).map some,
    xs.any (fun p => k.takesAwait p.1 p.2.kind && p.2.possibleAwait src),
    imports src .ts (xs.flatMap fun p => p.2.preorder),
    imports src .tsx (xs.flatMap fun p => p.2.preorder)⟩

def parameterTail (src : Source) : Node → Flow (Option Node)
  | .mk _ .parameter (.optionalMany _ fs) _ => fields src .parameter fs.childRoles
  | _ => .empty

def inspect (src : Source) (n : Node) : Row (Option Node) :=
  ⟨⟨«meta» src n, n.possibleAwait src, imports src .ts n.preorder, imports src .tsx n.preorder⟩,
    parameterTail src n, tag src n, n.flags.awaitContext,
    n.kind.passesAwait, n.acceptsAwait src, n.explicitModule⟩

def many (src : Source) (xs : List Node) : Flow (Option Node) :=
  xs.foldr (fun n rest => (inspect src n).child.join rest) .empty

theorem many_cons (src : Source) (x : Node) (xs : List Node) :
    many src (x :: xs) = (inspect src x).child.join (many src xs) := rfl

theorem many_append (src : Source) (xs ys : List Node) :
    many src (xs ++ ys) = (many src xs).join (many src ys) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.cons_append, many_cons, many_cons, ih, Flow.join_assoc]

theorem fields_append (src : Source) (k : Kind) (xs ys : List (String × Node)) :
    fields src k (xs ++ ys) = (fields src k xs).join (fields src k ys) := by
  simp only [fields, List.flatMap_append, List.find?_append, List.any_append, Flow.join,
    imports_append]
  cases (xs.flatMap fun p => p.2.preorder).find? (Node.isImportMeta src) <;> rfl

end FileSignal

end Spec.TypeScript.Full
