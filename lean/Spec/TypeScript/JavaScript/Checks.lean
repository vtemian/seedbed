import Spec.TypeScript.Full.CheckContextRank
import Spec.TypeScript.Full.CheckDirectiveRun
import Spec.TypeScript.Full.CheckJumpRank
import Spec.TypeScript.Full.CheckObjectRank
import Spec.TypeScript.Full.CheckOperatorRun
import Spec.TypeScript.Full.CheckStrictRun
import Spec.TypeScript.JavaScript.ModuleSyntax
import Spec.TypeScript.JavaScript.PrivateScope

namespace Spec.TypeScript.JavaScript

namespace Checks

def env (src : Source) (kind : FileKind) (base : SourceType) : Full.CheckEnv :=
  let dialect := match kind.scannerMode with
    | .ts => TypeScript.FileKind.ts
    | .tsx => TypeScript.FileKind.tsx
  ⟨src, dialect, kind.sourceType base == .module, none⟩

theorem mode (src : Source) (kind : FileKind) (base : SourceType) :
    (env src kind base).kind.mode = kind.scannerMode := by
  cases kind <;> rfl

theorem external (src : Source) (kind : FileKind) (base : SourceType) :
    (env src kind base).externalModule = true ↔ kind.sourceType base = .module := by
  simp only [env, beq_iff_eq]

def active : Full.CheckMask
  | .control_flow, name =>
    ["unbound_break", "unbound_continue", "cross_function", "return_outside", "static_return"].contains name
  | .labels, name => name == "break_target" || name == "continue_target"
  | .switch, name => name == "duplicate_default"
  | .throw, name => name == "line_break"
  | _, _ => false

open Full.JumpCheck Full.AbruptCheck in
def flow : Full.RankedChecks :=
  [(unboundBreak, 8), (unboundContinue, 9), (crossing, 10),
   (breakTarget, 12), (continueTarget, 13),
   (Full.AbruptCheck.duplicate, 14), (lineBreak, 15), (outside, 16), (inStatic, 17)]

open Full.JumpCheck Full.AbruptCheck in
theorem flow_exact : Full.rankedChecks active = flow := by
  rw [Full.ranked_at active (positions := [8, 9, 10, 12, 13, 14, 15, 16, 17]) (by decide +kernel)]
  simp only [flow, List.filterMap_cons, Full.indexedCheck, unboundBreak_index,
    unboundContinue_index, crossing_index, breakTarget_index, continueTarget_index,
    Full.AbruptCheck.duplicate_index, lineBreak_index, outside_index, static_index,
    Option.map_some, List.filterMap_nil]

def labelVisit (v : Full.Visit) : Full.Visit :=
  {v with path := v.path.takeWhile fun a => !a.parent.kind.jumpBoundary}

theorem label_reset (n : Full.Node) (a : Full.Ancestor) (path : List Full.Ancestor)
    (h : a.parent.kind.jumpBoundary = true) :
    labelVisit ⟨n, a :: path⟩ = ⟨n, []⟩ := by
  simp [labelVisit, h]

def strictParameter : Full.SyntaxCheck :=
  {Full.DirectiveCheck.misplaced with run := fun e v =>
    if v.node.kind == .parameter then Full.DirectiveCheck.parameter e.src v.node v.path false
    else none}

theorem directive_key :
    checkAlternatives[0]? = some (strictParameter.rule, strictParameter.alternative.val) := by
  apply shared_key
  rw [Full.checkAlternatives, List.getElem?_map, Full.DirectiveCheck.misplaced_index]
  rfl

def strictMask : Full.CheckMask
  | .strict_names, name => name == "restricted" || name == "with_statement"
  | .operator_check, name => name == "delete_private"
  | _, _ => false

open Full.StrictCheck in
def strictNames : Full.RankedChecks :=
  [(restricted, 4), (withStatement, 5), (Full.OperatorCheck.deletePrivate, 35)]

open Full.StrictCheck in
theorem strict_exact : Full.rankedChecks strictMask = strictNames := by
  rw [Full.ranked_at strictMask (positions := [4, 5, 35]) (by decide +kernel)]
  simp only [strictNames, List.filterMap_cons, Full.indexedCheck, restricted_index, with_index,
    Full.OperatorCheck.private_index, Option.map_some, List.filterMap_nil]

def deletedName (e : Full.CheckEnv) (v : Full.Visit) : Option Span :=
  if v.node.kind == .identifier && Full.OperatorCheck.deleted v.path && v.strict e then
    some v.node.span
  else none

def deleteName : Full.SyntaxCheck := {Full.StrictCheck.deleted with run := deletedName}

theorem delete_key :
    checkAlternatives[6]? = some (deleteName.rule, deleteName.alternative.val) := by
  apply shared_key
  rw [Full.checkAlternatives, List.getElem?_map, Full.StrictCheck.deleted_index]
  rfl

theorem delete_grouping (e : Full.CheckEnv) (n : Full.Node) (a : Full.Ancestor)
    (path : List Full.Ancestor) (grouped : a.parent.kind = .parenthesizedExpression) :
    deleteName.run e ⟨n, a :: path⟩ = deleteName.run e ⟨n, path⟩ := by
  simp only [deleteName, deletedName, Full.OperatorCheck.deleted, Full.OperatorCheck.outside_cons,
    grouped, beq_self_eq_true, ↓reduceIte, Full.Visit.strict, Full.inheritedStrict]
  have id : Full.entersStrict e.src path a.parent = false := by
    rw [Full.entersStrict, grouped]
  rw [id, Bool.false_or]
  by_cases name : n.kind = .identifier
  · simp only [Full.entersStrict, name]
  · simp only [beq_eq_false_iff_ne.mpr name, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

def strictIssues (e : Full.CheckEnv) (v : Full.Visit) : List Full.SyntaxIssue :=
  strictNames.filterMap (Full.SyntaxCheck.issue e v) ++
    (Full.SyntaxCheck.issue e v (deleteName, 6)).toList

def privateMask : Full.CheckMask
  | .private_check, _ => true
  | .object_check, name => name == "private_name"
  | _, _ => false

def privateNames : Full.RankedChecks :=
  [(Full.PrivateCheck.reserved, 39), (Full.PrivateCheck.outside, 40),
   (Full.PrivateCheck.misplaced, 41), (Full.Objects.privateName, 63)]

theorem private_exact : Full.rankedChecks privateMask = privateNames := by
  rw [Full.ranked_at privateMask (positions := [39, 40, 41, 63]) (by decide +kernel)]
  simp only [privateNames, List.filterMap_cons, Full.indexedCheck, Full.ContextCheck.reserved_index,
    Full.ContextCheck.outside_index, Full.ContextCheck.misplaced_index, Full.Objects.private_index,
    Option.map_some, List.filterMap_nil]

def privateScope (src : Source) (v : Full.Visit) : Full.Best :=
  (PrivateScope.violation src v).map fun span => ⟨.private_name, ⟨"hash", by decide⟩, span, 360⟩

theorem private_key : checkAlternatives[360]? = some (.private_name, "hash") := by
  have size : Full.checkAlternatives.length = 352 := by
    rw [Full.checkAlternatives, List.length_map, Full.checkAlternatives_size]
  rw [checkAlternatives, List.getElem?_append_right (by rw [size]; decide), size]
  rfl

def atVisit (e : Full.CheckEnv) (v : Full.Visit) : List Full.SyntaxIssue :=
  flow.filterMap (Full.SyntaxCheck.issue e v) ++
    (Full.SyntaxCheck.issue e (labelVisit v) (Full.JumpCheck.duplicate, 11)).toList ++
    (Full.SyntaxCheck.issue e v (strictParameter, 0)).toList ++
    strictIssues e v ++
    privateNames.filterMap (Full.SyntaxCheck.issue e v) ++
    (privateScope e.src v).toList ++
    (ModuleSyntax.atVisit v).toList

def candidates (e : Full.CheckEnv) (root : Full.Node) : List Full.SyntaxIssue :=
  (root.visits []).flatMap (atVisit e)

def check (e : Full.CheckEnv) (root : Full.Node) : Full.Best :=
  Full.firstIssue (candidates e root)

theorem clean (e : Full.CheckEnv) (root : Full.Node) :
    check e root = none ↔ ∀ v ∈ root.visits [], atVisit e v = [] := by
  rw [check, Full.firstIssue_none, candidates, List.flatMap_eq_nil_iff]

theorem minimum {e : Full.CheckEnv} {root : Full.Node} {issue : Full.SyntaxIssue}
    (hit : check e root = some issue) :
    (∃ v ∈ root.visits [], issue ∈ atVisit e v) ∧
      (∀ v ∈ root.visits [], ∀ i ∈ atVisit e v, issue.noLater i) ∧
      ∃ before after, candidates e root = before ++ issue :: after ∧
        ∀ x ∈ before, ¬ x.noLater issue := by
  obtain ⟨before, after, shape, prior, least⟩ := Full.firstIssue_stable hit
  exact ⟨List.mem_flatMap.mp (Full.firstIssue_some hit).1,
    fun v hv i hi => least i (List.mem_flatMap.mpr ⟨v, hv, hi⟩),
    before, after, shape, prior⟩

def step (e : Full.CheckEnv) (best : Full.Best) (v : Full.Visit) : Full.Best :=
  Full.earlier best (Full.firstIssue (atVisit e v))

theorem cursor (e : Full.CheckEnv) (root : Full.Node) :
    Full.CheckCursor.run (step e) [] (.enter root) none = check e root := by
  rw [Full.CheckCursor.run_eq, Full.Visit.reduce_eq]
  change (Full.Visit.walk [⟨root, []⟩]).foldl (step e) none = _
  rw [Full.Visit.walk_singleton]
  calc
    _ = (candidates e root).foldl Full.recordIssue none := by
      rw [candidates, List.foldl_flatMap]
      simp only [Full.fold_issues]
      rfl
    _ = _ := Full.fold_issues _ none

end Checks

def read (src : Source) (kind : FileKind) (base : SourceType) (depth : Nat) : CheckedReply :=
  finishChecked (fun f => Checks.check (Checks.env src kind base) (tree src f))
    (parse src kind base depth)

end Spec.TypeScript.JavaScript
