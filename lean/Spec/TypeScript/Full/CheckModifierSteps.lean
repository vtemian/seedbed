import Spec.TypeScript.Full.CheckModifier
import Spec.TypeScript.Full.CheckRoleSlots

namespace Spec.TypeScript.Full.Modifiers

abbrev Answer := Option (Alternative .modifier_check × Span)

structure Seen where
  isPublic : Bool
  isPrivate : Bool
  isProtected : Bool
  accessor : Bool
  readonly : Bool
  exported : Bool
  defaulted : Bool
  declared : Bool
  isAbstract : Bool
  overriding : Option Span
  inStatic : Option Span
  waits : Option Span

def has (xs : List Node) (k : Kind) : Bool := xs.any (·.kind == k)

def spot (xs : List Node) (k : Kind) : Option Span := (xs.find? (·.kind == k)).map Node.span

def collect (xs : List Node) : Seen where
  isPublic := has xs .publicKeyword
  isPrivate := has xs .privateKeyword
  isProtected := has xs .protectedKeyword
  accessor := has xs .accessorKeyword
  readonly := has xs .readonlyKeyword
  exported := has xs .exportKeyword
  defaulted := has xs .defaultKeyword
  declared := has xs .declareKeyword
  isAbstract := has xs .abstractKeyword
  overriding := spot xs .overrideKeyword
  inStatic := spot xs .staticKeyword
  waits := spot xs .asyncKeyword

theorem has_spot (xs : List Node) (k : Kind) : has xs k = (spot xs k).isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [has, spot, List.any_cons, List.find?_cons]
    cases x.kind == k with
    | true => rfl
    | false => exact ih

theorem has_cons (x : Node) (xs : List Node) (k : Kind) :
    has (x :: xs) k = (x.kind == k || has xs k) := rfl

theorem spot_cons (x : Node) (xs : List Node) (k : Kind) :
    spot (x :: xs) k = if x.kind == k then some x.span else spot xs k := by
  rw [spot, List.find?_cons]
  cases x.kind == k <;> rfl

theorem visible_eq (xs : List Node) : xs.any (·.kind.visibility) =
    (has xs .publicKeyword || has xs .privateKeyword || has xs .protectedKeyword) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.any_cons, ih, has_cons, has_cons, has_cons, Kind.visibility]
    generalize has xs .publicKeyword = a
    generalize has xs .privateKeyword = b
    generalize has xs .protectedKeyword = c
    generalize (x.kind == .publicKeyword) = d
    generalize (x.kind == .privateKeyword) = e
    generalize (x.kind == .protectedKeyword) = f
    revert a b c d e f
    decide

def visible (s : Seen) (hidden : Bool) (at_ : Span) : Answer :=
  if s.isPublic || s.isPrivate || s.isProtected then some (⟨"visibility", by decide⟩, at_)
  else if s.overriding.isSome || (s.inStatic.isSome || (s.accessor || (s.readonly || s.waits.isSome)))
    then some (⟨"order", by decide⟩, at_)
  else if s.isAbstract then
    if hidden then some (⟨"conflict", by decide⟩, at_) else some (⟨"order", by decide⟩, at_)
  else none

def overrides (s : Seen) (at_ : Span) : Answer :=
  if s.overriding.isSome then some (⟨"duplicate", by decide⟩, at_)
  else if s.declared then some (⟨"conflict", by decide⟩, at_)
  else if s.readonly || (s.accessor || s.waits.isSome) then some (⟨"order", by decide⟩, at_)
  else none

def statics (s : Seen) (at_ : Span) : Answer :=
  if s.inStatic.isSome then some (⟨"duplicate", by decide⟩, at_)
  else if s.readonly || (s.waits.isSome || s.accessor) then some (⟨"order", by decide⟩, at_)
  else if s.isAbstract then some (⟨"conflict", by decide⟩, at_)
  else if s.overriding.isSome then some (⟨"order", by decide⟩, at_)
  else none

def field (repeated conflict : Bool) (at_ : Span) : Answer :=
  if repeated then some (⟨"duplicate", by decide⟩, at_)
  else if conflict then some (⟨"conflict", by decide⟩, at_)
  else none

def exports (s : Seen) (at_ : Span) : Answer :=
  if s.exported then some (⟨"duplicate", by decide⟩, at_)
  else if s.declared || (s.isAbstract || s.waits.isSome) then some (⟨"order", by decide⟩, at_)
  else none

def declares (s : Seen) (at_ : Span) : Answer :=
  if s.declared then some (⟨"duplicate", by decide⟩, at_)
  else if s.waits.isSome || s.overriding.isSome then some (⟨"async_ambient", by decide⟩, at_)
  else if s.accessor then some (⟨"conflict", by decide⟩, at_)
  else none

def abstracts (s : Seen) (at_ : Span) : Answer :=
  if s.isAbstract then some (⟨"duplicate", by decide⟩, at_)
  else if s.inStatic.isSome || s.isPrivate then some (⟨"conflict", by decide⟩, at_)
  else match s.waits with
    | some prior => some (⟨"conflict", by decide⟩, prior)
    | none =>
      if s.overriding.isSome || s.accessor then some (⟨"order", by decide⟩, at_) else none

def asyncs (s : Seen) (at_ : Span) : Answer :=
  if s.waits.isSome then some (⟨"duplicate", by decide⟩, at_)
  else if s.declared then some (⟨"async_ambient", by decide⟩, at_)
  else if s.isAbstract then some (⟨"conflict", by decide⟩, at_)
  else none

def pair (s : Seen) (k : Kind) (at_ : Span) : Answer :=
  match k with
  | .publicKeyword | .protectedKeyword => visible s false at_
  | .privateKeyword => visible s true at_
  | .overrideKeyword => overrides s at_
  | .staticKeyword => statics s at_
  | .accessorKeyword => field s.accessor (s.readonly || s.declared) at_
  | .readonlyKeyword => field s.readonly s.accessor at_
  | .exportKeyword => exports s at_
  | .defaultKeyword => if s.exported then none else some (⟨"order", by decide⟩, at_)
  | .declareKeyword => declares s at_
  | .abstractKeyword => abstracts s at_
  | .asyncKeyword => asyncs s at_
  | _ => none

private def raw (h : Kind → Bool) (shown : Bool) (waits : Option Span) (k : Kind) (at_ : Span) :
    Answer :=
  if k.visibility then
    if shown then some (⟨"visibility", by decide⟩, at_)
    else if h .overrideKeyword || (h .staticKeyword || (h .accessorKeyword ||
      (h .readonlyKeyword || (h .asyncKeyword || false)))) then some (⟨"order", by decide⟩, at_)
    else if h .abstractKeyword then
      some (if k == .privateKeyword then (⟨"conflict", by decide⟩, at_)
        else (⟨"order", by decide⟩, at_))
    else none
  else if [Kind.overrideKeyword, .staticKeyword, .accessorKeyword, .readonlyKeyword,
      .exportKeyword, .declareKeyword, .abstractKeyword, .asyncKeyword].contains k && h k then
    some (⟨"duplicate", by decide⟩, at_)
  else match k with
  | .overrideKeyword =>
    if h .declareKeyword then some (⟨"conflict", by decide⟩, at_)
    else if h .readonlyKeyword || (h .accessorKeyword || (h .asyncKeyword || false)) then
      some (⟨"order", by decide⟩, at_)
    else none
  | .staticKeyword =>
    if h .readonlyKeyword || (h .asyncKeyword || (h .accessorKeyword || false)) then
      some (⟨"order", by decide⟩, at_)
    else if h .abstractKeyword then some (⟨"conflict", by decide⟩, at_)
    else if h .overrideKeyword then some (⟨"order", by decide⟩, at_)
    else none
  | .accessorKeyword =>
    if h .readonlyKeyword || (h .declareKeyword || false) then
      some (⟨"conflict", by decide⟩, at_) else none
  | .readonlyKeyword =>
    if h .accessorKeyword then some (⟨"conflict", by decide⟩, at_) else none
  | .exportKeyword =>
    if h .declareKeyword || (h .abstractKeyword || (h .asyncKeyword || false)) then
      some (⟨"order", by decide⟩, at_) else none
  | .defaultKeyword => if !h .exportKeyword then some (⟨"order", by decide⟩, at_) else none
  | .declareKeyword =>
    if h .asyncKeyword || (h .overrideKeyword || false) then
      some (⟨"async_ambient", by decide⟩, at_)
    else if h .accessorKeyword then some (⟨"conflict", by decide⟩, at_) else none
  | .abstractKeyword =>
    if h .staticKeyword || (h .privateKeyword || false) then some (⟨"conflict", by decide⟩, at_)
    else match waits with
      | some prior => some (⟨"conflict", by decide⟩, prior)
      | none => if h .overrideKeyword || (h .accessorKeyword || false) then
          some (⟨"order", by decide⟩, at_) else none
  | .asyncKeyword =>
    if h .declareKeyword then some (⟨"async_ambient", by decide⟩, at_)
    else if h .abstractKeyword then some (⟨"conflict", by decide⟩, at_) else none
  | _ => none

private theorem guarded {α : Type} (b : Bool) (x : α) :
    (do guard b; return x : Option α) = if b then some x else none := by
  cases b <;> rfl

private theorem raw_eq (xs : List Node) (m : Node) : modifierPair xs m =
    raw (has xs) (xs.any (·.kind.visibility)) (spot xs .asyncKeyword) m.kind m.span := by
  unfold modifierPair raw
  generalize m.kind = k
  generalize m.span = s
  cases k <;> try rfl
  all_goals
    simp only [guarded, spot]
    first
    | rfl
    | (cases xs.find? (·.kind == .asyncKeyword) <;> rfl)

private theorem flip (b : Bool) (x : Answer) :
    (if !b then x else none) = if b then none else x := by
  cases b <;> rfl

theorem pair_eq (xs : List Node) (m : Node) :
    modifierPair xs m = pair (collect xs) m.kind m.span := by
  rw [raw_eq, visible_eq]
  generalize m.kind = k
  generalize m.span = s
  cases k <;> try rfl
  all_goals
    simp only [raw, pair, visible, overrides, statics, field, exports, declares, abstracts, asyncs,
      collect, ← has_spot, Bool.or_false]
  all_goals first | rfl | exact flip _ _

structure Owner where
  inNamespace : Bool
  ambient : Bool
  parameter : Bool
  misplaced : Bool
  hidden : Bool

def namespaceOwner : List Ancestor → Bool
  | a :: _ => a.parent.kind == .moduleDeclaration && !a.parent.ambientModule
  | [] => false

def abstractMember (k : Kind) : Bool :=
  k.accessor || k == .methodDeclaration || k == .propertyDeclaration

def hiddenName (n : Node) : Bool := (n.atRole "name").any (·.kind == .privateIdentifier)

def ownerOf (n parent : Node) (path : List Ancestor) : Owner where
  inNamespace := namespaceOwner path
  ambient := parent.flags.ambient
  parameter := n.kind == .parameter
  misplaced := abstractMember n.kind &&
    !(parent.kind == .classDeclaration && parent.hasModifier .abstractKeyword)
  hidden := hiddenName n

def named (o : Owner) (k : Kind) (at_ : Span) : Answer :=
  if !o.hidden then none
  else if k.visibility then some (⟨"private_visibility", by decide⟩, at_)
  else if k == .declareKeyword || k == .abstractKeyword then
    some (⟨"private_modifier", by decide⟩, at_)
  else none

def owned (o : Owner) (k : Kind) (at_ : Span) : Answer :=
  if k == .defaultKeyword && o.inNamespace then some (⟨"namespace_default", by decide⟩, at_)
  else if k == .asyncKeyword && o.ambient then some (⟨"async_ambient", by decide⟩, at_)
  else if o.parameter && [Kind.staticKeyword, .exportKeyword, .declareKeyword, .asyncKeyword].contains k
    then some (⟨"parameter", by decide⟩, at_)
  else if k == .abstractKeyword && o.misplaced then some (⟨"abstract_owner", by decide⟩, at_)
  else named o k at_

private def ownedSteps (a b c x y z e f g : Bool) (at_ : Span) : Answer := do
  if a then return (⟨"namespace_default", by decide⟩, at_)
  if b then return (⟨"async_ambient", by decide⟩, at_)
  if c then return (⟨"parameter", by decide⟩, at_)
  if x && y && !z then return (⟨"abstract_owner", by decide⟩, at_)
  guard e
  if f then return (⟨"private_visibility", by decide⟩, at_)
  guard g
  return (⟨"private_modifier", by decide⟩, at_)

private theorem owned_steps (a b c x y z e f g : Bool) (at_ : Span) :
    ownedSteps a b c x y z e f g at_ =
      if a then some (⟨"namespace_default", by decide⟩, at_)
      else if b then some (⟨"async_ambient", by decide⟩, at_)
      else if c then some (⟨"parameter", by decide⟩, at_)
      else if x && (y && !z) then some (⟨"abstract_owner", by decide⟩, at_)
      else if !e then none
      else if f then some (⟨"private_visibility", by decide⟩, at_)
      else if g then some (⟨"private_modifier", by decide⟩, at_)
      else none := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> cases e <;>
    cases f <;> cases g <;> rfl

theorem owned_eq (n parent : Node) (path : List Ancestor) (m : Node) :
    modifierOwner n parent path m = owned (ownerOf n parent path) m.kind m.span := by
  have place : path.head?.any (fun a =>
      a.parent.kind == .moduleDeclaration && !a.parent.ambientModule) = namespaceOwner path := by
    cases path <;> rfl
  rw [modifierOwner, place]
  exact owned_steps (m.kind == .defaultKeyword && namespaceOwner path)
    (m.kind == .asyncKeyword && parent.flags.ambient)
    (n.kind == .parameter &&
      [Kind.staticKeyword, .exportKeyword, .declareKeyword, .asyncKeyword].contains m.kind)
    (m.kind == .abstractKeyword) (abstractMember n.kind)
    (parent.kind == .classDeclaration && parent.hasModifier .abstractKeyword) (hiddenName n)
    m.kind.visibility (m.kind == .declareKeyword || m.kind == .abstractKeyword) m.span

def suspends (k : Kind) : Bool :=
  [Kind.methodDeclaration, .functionDeclaration, .functionExpression, .arrowFunction].contains k

def finish (k : Kind) (s : Seen) : Answer :=
  if k == .«constructor» then
    match s.inStatic with
    | some bad => some (⟨"constructor", by decide⟩, bad)
    | none => match s.overriding with
      | some bad => some (⟨"constructor", by decide⟩, bad)
      | none => match s.waits with
        | some bad => some (⟨"constructor", by decide⟩, bad)
        | none => none
  else if suspends k then none
  else match s.waits with
    | some bad => some (⟨"async_owner", by decide⟩, bad)
    | none => none

private def finishSteps (a b : Bool) (p q r : Option Node) : Answer := do
  if a then
    let bad ← p <|> q <|> r
    return (⟨"constructor", by decide⟩, bad.span)
  guard (!b)
  return (⟨"async_owner", by decide⟩, (← r).span)

private theorem finish_steps (a b : Bool) (p q r : Option Node) : finishSteps a b p q r =
    if a then
      match p.map Node.span with
      | some bad => some (⟨"constructor", by decide⟩, bad)
      | none => match q.map Node.span with
        | some bad => some (⟨"constructor", by decide⟩, bad)
        | none => match r.map Node.span with
          | some bad => some (⟨"constructor", by decide⟩, bad)
          | none => none
    else if b then none
    else match r.map Node.span with
      | some bad => some (⟨"async_owner", by decide⟩, bad)
      | none => none := by
  cases a <;> cases b <;> cases p <;> cases q <;> cases r <;> rfl

theorem finish_eq (n : Node) (xs : List Node) :
    finishModifiers n xs = finish n.kind (collect xs) :=
  finish_steps (n.kind == .«constructor») (suspends n.kind)
    (xs.find? (·.kind == .staticKeyword)) (xs.find? (·.kind == .overrideKeyword))
    (xs.find? (·.kind == .asyncKeyword))

def words (xs : List Node) : List Node := xs.filter (·.kind != .decorator)

def scan (n parent : Node) (path : List Ancestor) (xs ms : List Node) : Answer :=
  scanModifiers n parent path xs (words ms)

theorem scan_nil (n parent : Node) (path : List Ancestor) (xs : List Node) :
    scan n parent path xs [] = finish n.kind (collect xs) := finish_eq n xs

theorem scan_skip (n parent : Node) (path : List Ancestor) (xs ms : List Node) (m : Node)
    (on : m.kind = .decorator) : scan n parent path xs (m :: ms) = scan n parent path xs ms := by
  rw [scan, words, List.filter_cons, on]
  rfl

theorem scan_cons (n parent : Node) (path : List Ancestor) (xs ms : List Node) (m : Node)
    (off : m.kind ≠ .decorator) : scan n parent path xs (m :: ms) =
      ((pair (collect xs) m.kind m.span).or
        ((owned (ownerOf n parent path) m.kind m.span).or
          (scan n parent path (m :: xs) ms))) := by
  rw [scan, words, List.filter_cons, bne_iff_ne.mpr off]
  simp only [↓reduceIte, scanModifiers, pair_eq, owned_eq]
  cases pair (collect xs) m.kind m.span with
  | some => rfl
  | none => cases owned (ownerOf n parent path) m.kind m.span <;> rfl

theorem words_head (ms : List Node) :
    (words ms).head? = ms.find? (·.kind != .decorator) := List.head?_filter

def never : Kind → Bool
  | .classStaticBlockDeclaration | .propertyAssignment | .shorthandPropertyAssignment
  | .namespaceExportDeclaration => true
  | _ => false

def local_ (k : Kind) : Bool :=
  k == .classExpression || (k == .interfaceDeclaration || k == .typeAliasDeclaration)

def constructible (k : Kind) : Bool := k == .classDeclaration || k == .constructorType

def waiting (n : Node) (first : Kind) : Bool :=
  first == .awaitKeyword &&
    (n.atRole "declarationList").any (·.flags.declarationKind == some .awaitUsing)

def forbidden (n : Node) (first : Kind) (nested : Bool) : Bool :=
  if never n.kind then true
  else if !nested then false
  else if n.kind == .variableStatement then !waiting n first
  else local_ n.kind || ((n.kind == .functionDeclaration && first != .asyncKeyword) ||
    ((constructible n.kind && first != .abstractKeyword) ||
      (n.kind == .enumDeclaration && first != .constKeyword)))

theorem forbidden_eq (n parent : Node) (first : Kind) :
    forbiddenModifier n parent first =
      forbidden n first (parent.kind != .sourceFile && parent.kind != .moduleBlock) := by
  obtain ⟨s, k, fs, flags⟩ := n
  rw [forbiddenModifier, forbidden]
  generalize (parent.kind != .sourceFile && parent.kind != .moduleBlock) = nested
  cases k <;> cases nested <;> try rfl
  all_goals
    first
    | exact (Bool.or_false _).symm
    | rfl

def inspect (n parent : Node) (path : List Ancestor) : Answer :=
  match (n.childrenAt "modifiers").find? (·.kind != .decorator) with
  | none => none
  | some first =>
    if forbidden n first.kind (parent.kind != .sourceFile && parent.kind != .moduleBlock) then
      some (⟨"illegal", by decide⟩, first.span)
    else scan n parent path [] (n.childrenAt "modifiers")

def steps (n : Node) : List Ancestor → Answer
  | [] => none
  | a :: outer => if n.kind == .typeParameter then none else inspect n a.parent outer

private theorem pick (b : Bool) (hit : Alternative .modifier_check × Span) (rest : Answer) :
    (do
      if b then return hit
      rest) = if b then some hit else rest := by
  cases b <;> rfl

theorem issue_eq (env : CheckEnv) (n : Node) (path : List Ancestor)
    (values : n.childrenAt "modifiers" =
      (n.itemsAt "modifiers").toList.flatMap Initial.Items.values) :
    modifierCheckIssue env ⟨n, path⟩ = steps n path := by
  by_cases on : n.kind = .typeParameter
  · rw [modifierCheckIssue]
    simp only [on]
    cases path with
    | nil => rfl
    | cons a outer =>
      rw [steps, beq_iff_eq.mpr on]
      rfl
  cases path with
  | nil =>
    simp only [modifierCheckIssue, steps, bne_iff_ne.mpr on]
    cases n.itemsAt "modifiers" with
    | none => rfl
    | some mods => exact Option.bind_fun_none _
  | cons a outer =>
    simp only [modifierCheckIssue, steps, inspect, bne_iff_ne.mpr on, beq_eq_false_iff_ne.mpr on,
      forbidden_eq, values]
    cases n.itemsAt "modifiers" with
    | none => rfl
    | some mods =>
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← words_head]
      change (words mods.values).head?.bind _ = _
      cases (words mods.values).head? with
      | none => rfl
      | some first => exact pick _ _ _

private theorem modifiers_slot (k : Kind) : "modifiers" ∉ k.layout.map Slot.name ∨
    (∃ i : Nat, k.layout[i]? = some (Slot.optionalMany "modifiers")) ∨ k = .functionType := by
  cases k <;> first
    | exact .inl (by decide)
    | exact .inr (.inl ⟨0, rfl⟩)
    | exact .inr (.inl ⟨1, rfl⟩)
    | exact .inr (.inl ⟨2, rfl⟩)
    | exact .inr (.inl ⟨3, rfl⟩)
    | exact .inr (.inr rfl)

theorem modifiers_items (n : Node) : n.childrenAt "modifiers" =
    (n.itemsAt "modifiers").toList.flatMap Initial.Items.values := by
  rcases modifiers_slot n.kind with off | ⟨i, pos⟩ | on
  · rw [(CheckView.absence n _ off).1, (CheckView.absence n _ off).2]
    rfl
  · exact CheckView.optional_at pos
  · have found : (CheckView.fields n)[3]? = some ⟨"modifiers", .derived .absent⟩ := by
      obtain ⟨s, k, fs, flags⟩ := n
      cases on
      cases fs with
      | optionalMany _ rest => cases rest with
        | many _ rest => cases rest with
          | child _ rest => cases rest; rfl
    have got := CheckView.lookup found
    rw [got.1, got.2]
    rfl

end Spec.TypeScript.Full.Modifiers
