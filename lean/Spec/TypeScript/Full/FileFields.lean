import Spec.TypeScript.Full.FileSignal

namespace Spec.TypeScript.Full

open Initial

namespace FileSignal

inductive Use where
  | normal | masked | hidden

def usage (k : Kind) (key : String) : Use :=
  if k.takesAwait key .identifier then .normal
  else if k.takesAwait key .emptyStatement then .masked else .hidden

def select {α : Type} (use : Use) (r : Row α) : Flow α :=
  match use with
  | .normal => r.child
  | .masked => r.masked
  | .hidden => r.hidden

private theorem named (src : Source) (n : Node) :
    (tag src n).isName = (n.kind == .identifier) := by
  unfold tag
  cases n.kind <;> try rfl
  simp only []
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

private theorem policy (body mask : Bool) (n : Node) (src : Source) :
    let gate := fun (child : Kind) => child.passesAwait && !body &&
      !(child == .identifier && mask)
    let mode := if gate .identifier then Use.normal
      else if gate .emptyStatement then .masked else .hidden
    (select mode (inspect src n)).possible = (gate n.kind && n.possibleAwait src) := by
  dsimp only
  cases body <;> cases mask <;>
    simp [select, Row.child, Row.masked, Row.hidden, inspect, named, Kind.passesAwait]

theorem fields_nil (src : Source) (k : Kind) : fields src k [] = .empty := rfl

theorem fields_cons (src : Source) (k : Kind) (key : String) (n : Node) (xs : List (String × Node)) :
    fields src k ((key, n) :: xs) =
      (select (usage k key) (inspect src n)).join (fields src k xs) := by
  change fields src k ([(key, n)] ++ xs) = _
  rw [fields_append]
  apply congrArg (fun (x : Flow (Option Node)) => x.join (fields src k xs))
  have hp : (select (usage k key) (inspect src n)).possible =
      (k.takesAwait key n.kind && n.possibleAwait src) := by
    unfold usage Kind.takesAwait
    exact policy _ _ n src
  have hm : (select (usage k key) (inspect src n)).meta = «meta» src n := by
    cases usage k key <;> rfl
  have ht : (select (usage k key) (inspect src n)).ts = imports src .ts n.preorder := by
    cases usage k key <;> rfl
  have hu : (select (usage k key) (inspect src n)).tsx = imports src .tsx n.preorder := by
    cases usage k key <;> rfl
  have pair : Flow.mk («meta» src n) (k.takesAwait key n.kind && n.possibleAwait src)
      (imports src .ts n.preorder) (imports src .tsx n.preorder) =
      select (usage k key) (inspect src n) := by rw [← hm, ← hp, ← ht, ← hu]
  simpa [fields, «meta»] using! pair

theorem fields_many (src : Source) (k : Kind) (key : String) (xs : List Node)
    (mode : usage k key = .normal) :
    fields src k (xs.map (Prod.mk key)) = many src xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, fields_cons, mode, ih]; rfl

theorem fields_optional (src : Source) (k : Kind) (key : String) (x : Option Node) :
    fields src k (x.toList.map (Prod.mk key)) =
      (x.map (fun n => select (usage k key) (inspect src n))).getD .empty := by
  cases x
  · rfl
  · rw [Option.toList_some, List.map_singleton, fields_cons, fields_nil, Flow.join_empty]; rfl

private theorem attach_any {α : Type} (xs : List α) (test : α → Bool) :
    (xs.attach.any fun x => test x.val) = xs.any test := by
  calc
    _ = (xs.attach.map Subtype.val).any test := by rw [List.any_map]; rfl
    _ = _ := by rw [List.attach_map_subtype_val]

def assemble (root : Option (Option Node)) (word : Bool) (ts tsx : ImportHints)
    (inner : Flow (Option Node))
    (tail : Flow (Option Node)) (label : Tag) (active passes accepts explicit : Bool) :
    Row (Option Node) :=
  ⟨⟨root <|> inner.meta, word || (accepts && inner.possible),
      ts.merge inner.ts, tsx.merge inner.tsx⟩,
    tail, label, active, passes, accepts, explicit⟩

theorem inspect_eq (src : Source) (n : Node) :
    inspect src n =
      assemble (if n.isImportMeta src then some (some n) else none) (n.identifierIs src "await")
        (n.importHints src .ts) (n.importHints src .tsx)
        (fields src n.kind n.childRoles) (parameterTail src n) (tag src n)
        n.flags.awaitContext n.kind.passesAwait (n.acceptsAwait src) n.explicitModule := by
  unfold inspect «meta» assemble fields
  rw [Node.preorder_eq, List.find?_cons, imports_cons, imports_cons, Node.possibleAwait, attach_any n.childRoles
    (fun p => n.kind.takesAwait p.1 p.2.kind && p.2.possibleAwait src),
    ← Node.childRoles_map n, List.flatMap_map]
  cases n.isImportMeta src <;> rfl

theorem inspect_mk (src : Source) (span : Span) (k : Kind)
    (fs : Fields Node k.layout) (flags : Flags) :
    let n := Node.mk span k fs flags
    inspect src n =
      assemble (if n.isImportMeta src then some (some n) else none) (n.identifierIs src "await")
        (n.importHints src .ts) (n.importHints src .tsx)
        (fields src k fs.childRoles) (parameterTail src n) (tag src n)
        flags.awaitContext k.passesAwait (n.acceptsAwait src) n.explicitModule :=
  inspect_eq src _

end FileSignal

end Spec.TypeScript.Full
