import Spec.TypeScript.Full.CheckCursor
import Spec.TypeScript.Full.CheckRegistry
import Spec.TypeScript.JavaScript.File

namespace Spec.TypeScript.JavaScript

inductive CheckedReply where
  | hit (file : File) (stop : Nat) (trace : Initial.Derivation)
  | fail (reason : Initial.Failure)
  | violation (issue : Full.SyntaxIssue)

def finishChecked (check : File → Full.Best) : Initial.Reply File → CheckedReply
  | .fail why => .fail why
  | .hit f stop tr =>
    match check f with
    | none => .hit f stop tr
    | some issue => .violation issue

section

variable {check : File → Full.Best} {raw : Initial.Reply File}

theorem checked_fail {why : Initial.Failure} :
    finishChecked check raw = .fail why ↔ raw = .fail why := by
  cases raw with
  | fail => simp [finishChecked]
  | hit f => cases h : check f <;> simp [finishChecked, h]

theorem checked_hit {f : File} {stop : Nat} {tr : Initial.Derivation} :
    finishChecked check raw = .hit f stop tr ↔ raw = .hit f stop tr ∧ check f = none := by
  cases raw with
  | fail => simp [finishChecked]
  | hit x => cases h : check x <;> simp [finishChecked, h] <;> grind

theorem checked_violation {issue : Full.SyntaxIssue} :
    finishChecked check raw = .violation issue ↔
      ∃ f stop tr, raw = .hit f stop tr ∧ check f = some issue := by
  cases raw with
  | fail => simp [finishChecked]
  | hit f => cases h : check f <;> simp [finishChecked, h]

end

namespace ModuleSyntax

inductive Restriction where
  | importType | exportStar | exportNamed | exportNamespace
  | importName | importAlias | exportName | exportAlias
  deriving DecidableEq

def Restriction.issue (span : Span) : Restriction → Full.SyntaxIssue
  | .importType => ⟨.import_clause, ⟨"type", by decide⟩, span, 352⟩
  | .exportStar => ⟨.export_declaration, ⟨"star", by decide⟩, span, 353⟩
  | .exportNamed => ⟨.export_declaration, ⟨"named", by decide⟩, span, 354⟩
  | .exportNamespace => ⟨.export_declaration, ⟨"namespace", by decide⟩, span, 355⟩
  | .importName => ⟨.import_specifier, ⟨"type", by decide⟩, span, 356⟩
  | .importAlias => ⟨.import_specifier, ⟨"type_alias", by decide⟩, span, 357⟩
  | .exportName => ⟨.export_specifier, ⟨"type", by decide⟩, span, 358⟩
  | .exportAlias => ⟨.export_specifier, ⟨"type_alias", by decide⟩, span, 359⟩

def keys : List (Rule × String) :=
  [(.import_clause, "type"), (.export_declaration, "star"), (.export_declaration, "named"),
   (.export_declaration, "namespace"), (.import_specifier, "type"),
   (.import_specifier, "type_alias"), (.export_specifier, "type"), (.export_specifier, "type_alias")]

end ModuleSyntax

def checkAlternatives : List (Rule × String) :=
  Full.checkAlternatives ++ (ModuleSyntax.keys ++ [(.private_name, "hash")])

theorem checkAlternatives_unique : checkAlternatives.Nodup := by decide +kernel

theorem shared_key {i : Nat} {key : Rule × String} (h : Full.checkAlternatives[i]? = some key) :
    checkAlternatives[i]? = some key := by
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp h
  rw [checkAlternatives, List.getElem?_append_left bound]
  exact h

namespace ModuleSyntax

theorem Restriction.key (r : Restriction) (span : Span) :
    let i := r.issue span
    checkAlternatives[i.priority]? = some (i.rule, i.alternative.val) := by
  have size : Full.checkAlternatives.length = 352 := by
    rw [Full.checkAlternatives, List.length_map, Full.checkAlternatives_size]
  have bound : Full.checkAlternatives.length ≤ (r.issue span).priority := by
    rw [size]
    cases r <;> simp [Restriction.issue]
  dsimp only
  rw [checkAlternatives, List.getElem?_append_right bound, size]
  cases r <;> simp [Restriction.issue, keys]

def declaration (n : Full.Node) : Restriction :=
  if n.kind == .importDeclaration then .importType
  else match n.atRole "exportClause" with
    | none => .exportStar
    | some c => if c.kind == .namespaceExport then .exportNamespace else .exportNamed

def specifier (n : Full.Node) : Restriction :=
  if n.kind == .importSpecifier then
    if n.hasRole "propertyName" then .importAlias else .importName
  else if n.hasRole "propertyName" then .exportAlias else .exportName

def atVisit (v : Full.Visit) : Full.Best :=
  let n := v.node
  if n.typeOnlyModule then some ((declaration n).issue n.span)
  else if Full.typeSpecifier n then some ((specifier n).issue n.span)
  else none

theorem atVisit_none (v : Full.Visit) :
    atVisit v = none ↔ v.node.typeOnlyModule = false ∧ Full.typeSpecifier v.node = false := by
  cases h : v.node.typeOnlyModule <;> cases g : Full.typeSpecifier v.node <;> simp [atVisit, h, g]

def candidates (root : Full.Node) : List Full.SyntaxIssue :=
  (root.visits []).filterMap atVisit

def check (root : Full.Node) : Full.Best := Full.firstIssue (candidates root)

theorem clean (root : Full.Node) :
    check root = none ↔
      ∀ v ∈ root.visits [], v.node.typeOnlyModule = false ∧ Full.typeSpecifier v.node = false := by
  rw [check, Full.firstIssue_none, candidates]
  simp only [← atVisit_none, List.filterMap_eq_nil_iff]

theorem minimum {root : Full.Node} {issue : Full.SyntaxIssue} (hit : check root = some issue) :
    (∃ v ∈ root.visits [], atVisit v = some issue) ∧
      ∀ v ∈ root.visits [], ∀ i, atVisit v = some i → issue.noLater i := by
  obtain ⟨found, least⟩ := Full.firstIssue_some hit
  exact ⟨List.mem_filterMap.mp found, fun v h i e => least i (List.mem_filterMap.mpr ⟨v, h, e⟩)⟩

def step (best : Full.Best) (v : Full.Visit) := Full.earlier best (atVisit v)

private theorem fold (vs : List Full.Visit) (best : Full.Best) :
    vs.foldl step best = (vs.filterMap atVisit).foldl Full.recordIssue best := by
  induction vs generalizing best with
  | nil => rfl
  | cons v vs ih =>
    cases h : atVisit v <;> simp [step, h, Full.earlier_none, ih, Full.recordIssue]

theorem cursor (root : Full.Node) :
    Full.CheckCursor.run step [] (.enter root) none = check root := by
  rw [Full.CheckCursor.run_eq, Full.Visit.reduce_eq]
  change (Full.Visit.walk [⟨root, []⟩]).foldl step none = _
  rw [Full.Visit.walk_singleton, fold, Full.fold_issues]
  rfl

def read (src : Source) (kind : FileKind) (defaultType : SourceType) (depth : Nat) : CheckedReply :=
  finishChecked (fun f => check (tree src f)) (parse src kind defaultType depth)

end ModuleSyntax

end Spec.TypeScript.JavaScript
