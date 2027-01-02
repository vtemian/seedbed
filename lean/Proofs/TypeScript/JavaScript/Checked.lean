import Proofs.TypeScript.JavaScript.ModuleSyntax
import Proofs.TypeScript.JavaScript.PrivateScope
import Spec.TypeScript.JavaScript.DirectiveExamples
import Spec.TypeScript.JavaScript.FlowExamples
import Spec.TypeScript.JavaScript.PrivateExamples
import Spec.TypeScript.JavaScript.StrictExamples
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.javascript.checked

open Spec.TypeScript check_stack check_view
open Suite.Insts

private theorem shared_result {e : Full.CheckEnv} {v : Full.Visit} {xs : Full.RankedChecks}
    {f : Evaluator} (h : Implements e v xs f) :
    f none ⦃ r => BestRel r (Full.firstIssue (xs.filterMap (Full.SyntaxCheck.issue e v))) ⦄ := by
  apply WP.spec_mono (h Winner.none)
  intro r found
  rw [Full.runRanked_eq] at found
  exact shared_winner found

open parser.full.checked in
private theorem flow_spec {src : Slice U8} {x : source_file.SourceFile} {h : Handle} {n : Full.Node}
    (all : Complete (specSource src) x) (node : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) x).Path s fs)
    (e : Full.CheckEnv) (bytes : e.src = specSource src) (kind : x.source_kind.spec = e.kind) :
    flow src x h info s ⦃ r => BestRel r (Full.firstIssue (JavaScript.Checks.flow.filterMap
      (Full.SyntaxCheck.issue e ⟨n, Full.CheckCursor.path fs⟩))) ⦄ := by
  rw [flow]
  apply WP.spec_bind (check.flow.check_control_flow_using src all node path e bytes kind)
  intro control seen
  apply WP.spec_bind (check.flow.check_switch_using src all node hdr e bytes kind
    (Full.CheckCursor.path fs))
  intro duplicate dup
  apply WP.spec_bind (check.flow.check_throw_using all node hdr e (Full.CheckCursor.path fs))
  intro line br
  let v : Full.Visit := ⟨n, Full.CheckCursor.path fs⟩
  have unboundBreak := @record_slot e v UNBOUND_BREAK Full.JumpCheck.unboundBreak _
    (by unfold UNBOUND_BREAK; exact Full.JumpCheck.unboundBreak_index) seen.jumps.unboundBreak
  have unboundContinue := @record_slot e v UNBOUND_CONTINUE Full.JumpCheck.unboundContinue _
    (by unfold UNBOUND_CONTINUE; exact Full.JumpCheck.unboundContinue_index) seen.jumps.unboundContinue
  have cross := @record_slot e v CROSS_FUNCTION Full.JumpCheck.crossing _
    (by unfold CROSS_FUNCTION; exact Full.JumpCheck.crossing_index) seen.jumps.crossing
  have breakTarget := @record_slot e v BREAK_TARGET Full.JumpCheck.breakTarget _
    (by unfold BREAK_TARGET; exact Full.JumpCheck.breakTarget_index) seen.jumps.breakTarget
  have continueTarget := @record_slot e v CONTINUE_TARGET Full.JumpCheck.continueTarget _
    (by unfold CONTINUE_TARGET; exact Full.JumpCheck.continueTarget_index) seen.jumps.continueTarget
  have second := @record_slot e v DUPLICATE_DEFAULT Full.AbruptCheck.duplicate _
    (by unfold DUPLICATE_DEFAULT; exact Full.AbruptCheck.duplicate_index) dup
  have splitThrow := @record_slot e v THROW_LINE_BREAK Full.AbruptCheck.lineBreak _
    (by unfold THROW_LINE_BREAK; exact Full.AbruptCheck.lineBreak_index) br
  have top := @record_slot e v RETURN_OUTSIDE Full.AbruptCheck.outside _
    (by unfold RETURN_OUTSIDE; exact Full.AbruptCheck.outside_index) seen.returns.outer
  have block := @record_slot e v STATIC_RETURN Full.AbruptCheck.inStatic _
    (by unfold STATIC_RETURN; exact Full.AbruptCheck.static_index) seen.returns.block
  have result := shared_result (unboundBreak.append (unboundContinue.append
    (cross.append (breakTarget.append (continueTarget.append (second.append
      (splitThrow.append (top.append block))))))))
  rw [show UNBOUND_BREAK.val = 8 by unfold UNBOUND_BREAK; rfl,
    show UNBOUND_CONTINUE.val = 9 by unfold UNBOUND_CONTINUE; rfl,
    show CROSS_FUNCTION.val = 10 by unfold CROSS_FUNCTION; rfl,
    show BREAK_TARGET.val = 12 by unfold BREAK_TARGET; rfl,
    show CONTINUE_TARGET.val = 13 by unfold CONTINUE_TARGET; rfl,
    show DUPLICATE_DEFAULT.val = 14 by unfold DUPLICATE_DEFAULT; rfl,
    show THROW_LINE_BREAK.val = 15 by unfold THROW_LINE_BREAK; rfl,
    show RETURN_OUTSIDE.val = 16 by unfold RETURN_OUTSIDE; rfl,
    show STATIC_RETURN.val = 17 by unfold STATIC_RETURN; rfl] at result
  exact result

private theorem shared_slot (e : Full.CheckEnv) (v : Full.Visit) (p : Usize)
    {i : Nat} {c : Full.SyntaxCheck} {s : Option text.Span}
    (index : Full.syntaxChecks[i]? = some c) (same : p.val = i)
    (hit : s.map specSpan = c.run e v) :
    Implements e v [(c, i)] (fun b => parser.full.checked.record b p s) := by
  rw [← same] at index ⊢
  exact parser.full.checked.record_slot index hit

private theorem single (hit : Full.Best) : Full.firstIssue hit.toList = hit := by
  cases hit <;> rfl

private theorem record_at {p : Usize} {rule : Rule} {alt : Alternative rule}
    {s : Option text.Span} {expected : Option Span} {best : Option Issue} {b : Full.Best}
    (key : JavaScript.checkAlternatives[p.val]? = some (rule, alt.val))
    (found : s.map specSpan = expected)
    (prior : BestRel best b) :
    parser.full.checked.record best p s ⦃ r =>
      BestRel r (Full.earlier b (expected.map fun span => ⟨rule, alt, span, p.val⟩)) ⦄ := by
  cases s with
  | none =>
    simp only [← found, Option.map_none, Full.earlier_none]
    exact (WP.spec_ok _).mpr prior
  | some span =>
    have hit : BestRel (some ⟨p, span⟩) (expected.map fun t => ⟨rule, alt, t, p.val⟩) := by
      simp only [← found, Option.map_some]
      exact .some ⟨rfl, rfl, key⟩
    exact earlier_for_spec prior hit

private theorem record_key {env : Full.CheckEnv} {v : Full.Visit} {p : Usize}
    {c : Full.SyntaxCheck} {s : Option text.Span} {best : Option Issue} {b : Full.Best}
    (key : JavaScript.checkAlternatives[p.val]? = some (c.rule, c.alternative.val))
    (found : s.map specSpan = c.run env v)
    (prior : BestRel best b) :
    parser.full.checked.record best p s ⦃ r =>
      BestRel r (Full.earlier b (Full.SyntaxCheck.issue env v (c, p.val))) ⦄ :=
  record_at (alt := c.alternative) key found prior

private theorem identifier_eq (t : Tag) : check.strict_names.simple t = ok (t.view == .identifier) := by
  cases t <;> rfl

private theorem strict_delete_spec {src : Slice U8} {x : source_file.SourceFile} {h : Handle}
    {n : Full.Node} (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) x).Path s fs)
    (e : Full.CheckEnv) (bytes : e.src = specSource src) :
    check.strict_names.strict_delete src x h info (s, e.externalModule) ⦃ r =>
      r.map specSpan = JavaScript.Checks.deleteName.run e ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  simp only [check.strict_names.strict_delete, JavaScript.Checks.deleteName, JavaScript.Checks.deletedName,
    identifier_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .identifier with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    apply WP.spec_bind (check.operator.outside_spec all path)
    intro parent view
    rw [check.operator.deleted_eq, view, Std.bind_ok, Full.OperatorCheck.deleted]
    cases (Full.OperatorCheck.outside (Full.CheckCursor.path fs)).any (· == .deleteExpression) with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      simp only [↓reduceIte, Bool.true_and]
      apply WP.spec_bind (check.strict.strict_spec all node path e bytes)
      rintro _ rfl
      cases (Full.Visit.mk n (Full.CheckCursor.path fs)).strict e with
      | false => exact (WP.spec_ok _).mpr rfl
      | true => exact (WP.spec_ok _).mpr (congrArg some hdr.span)

private theorem is_module_eq (goal : SourceType) :
    is_module goal = ok (goal.spec == .module) := by
  cases goal <;> rfl

open parser.full.checked in
private theorem strict_names_spec {src : Slice U8} {x : source.SourceFile} {h : Handle}
    {n : Full.Node} (all : Complete (specSource src) x.storage)
    (node : At (specSource src) x.storage h n) {info : Header} (hdr : HeaderRel info n)
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) x.storage).Path s fs)
    (e : Full.CheckEnv) (bytes : e.src = specSource src) (kind : x.storage.source_kind.spec = e.kind)
    (external : (x.goal.spec == .module) = e.externalModule) :
    strict_names src x h info s ⦃ r => BestRel r
      (Full.firstIssue (JavaScript.Checks.strictIssues e ⟨n, Full.CheckCursor.path fs⟩)) ⦄ := by
  rw [strict_names, source.SourceFile.source_type, Std.bind_ok, is_module_eq, external, Std.bind_ok]
  apply WP.spec_bind (check.strict_names.check_strict_names_in_spec all node hdr path e bytes kind)
  intro hits seen
  apply WP.spec_bind (check.operator.deletion_spec src all node hdr path e bytes kind true)
  intro field priv
  let v : Full.Visit := ⟨n, Full.CheckCursor.path fs⟩
  have restricted := @shared_slot e v STRICT_RESTRICTED _ _ hits.restricted
    Full.StrictCheck.restricted_index (by unfold STRICT_RESTRICTED; rfl)
    (congrArg Full.StrictCheck.Result.restricted seen)
  have withStatement := @shared_slot e v STRICT_WITH _ _ hits.with_statement
    Full.StrictCheck.with_index (by unfold STRICT_WITH; rfl)
    (congrArg Full.StrictCheck.Result.withStatement seen)
  have privateField := @shared_slot e v OPERATOR_DELETE_PRIVATE _ _ field
    Full.OperatorCheck.private_index delete_private_priority priv
  rw [← Std.bind_assoc, ← Std.bind_assoc]
  apply WP.spec_bind (shared_result (Implements.append (restricted.append withStatement) privateField))
  intro best prior
  apply WP.spec_bind (strict_delete_spec all node hdr path e bytes)
  intro identifier found
  have recorded := record_key (p := STRICT_DELETE) (c := JavaScript.Checks.deleteName) (env := e)
    (v := v) (by unfold STRICT_DELETE; exact JavaScript.Checks.delete_key) found prior
  rw [show STRICT_DELETE.val = 6 by unfold STRICT_DELETE; rfl] at recorded
  rw [JavaScript.Checks.strictIssues, Full.firstIssue_append, single]
  exact recorded

open parser.full.checked in
private theorem private_names_spec {src : Slice U8} {x : source_file.SourceFile} {h : Handle}
    {n : Full.Node} (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) x).Path s fs)
    (e : Full.CheckEnv) (bytes : e.src = specSource src) :
    private_names src x h info s ⦃ r => BestRel r
      (Full.firstIssue (JavaScript.Checks.privateNames.filterMap
        (Full.SyntaxCheck.issue e ⟨n, Full.CheckCursor.path fs⟩))) ⦄ := by
  rw [private_names]
  apply WP.spec_bind (check.private_check.check_private_check_using src all node hdr path e bytes)
  intro hits seen
  apply WP.spec_bind (check.object_check.private_name_spec all hdr path e)
  intro key found
  let v : Full.Visit := ⟨n, Full.CheckCursor.path fs⟩
  have reserved := @shared_slot e v PRIVATE_RESERVED _ _ hits.reserved
    Full.ContextCheck.reserved_index (by unfold PRIVATE_RESERVED; rfl)
    (congrArg Full.PrivateCheck.Result.reserved seen)
  have outside := @shared_slot e v PRIVATE_OUTSIDE _ _ hits.outside
    Full.ContextCheck.outside_index (by unfold PRIVATE_OUTSIDE; rfl)
    (congrArg Full.PrivateCheck.Result.outside seen)
  have misplaced := @shared_slot e v PRIVATE_MISPLACED _ _ hits.misplaced
    Full.ContextCheck.misplaced_index (by unfold PRIVATE_MISPLACED; rfl)
    (congrArg Full.PrivateCheck.Result.misplaced seen)
  have object := @shared_slot e v OBJECT_PRIVATE _ _ key
    Full.Objects.private_index (by unfold OBJECT_PRIVATE; rfl) found
  exact shared_result (reserved.append (outside.append (misplaced.append object)))

private def ops (src : Slice U8) (x : source.SourceFile) : Operations :=
  ⟨Seedbed_typescriptParserFullCheck_stackView.next ⟨src, x⟩,
   Seedbed_typescriptParserFullCheck_stackView.visit ⟨src, x⟩⟩

private theorem sound {src : Slice U8} {x : source.SourceFile}
    (all : Complete (specSource src) x.storage) (e : Full.CheckEnv)
    (bytes : e.src = specSource src) (kind : x.storage.source_kind.spec = e.kind)
    (external : (x.goal.spec == .module) = e.externalModule) :
    Sound (ops src x) (projection (specSource src) x.storage)
      (JavaScript.Checks.step e) (fun _ => True) JavaScript.checkAlternatives := by
  constructor
  · intro h n c xs node suffix
    exact check_view.next_spec all node suffix
  · intro h n s fs b a node path best _
    change Seedbed_typescriptParserFullCheck_stackView.visit ⟨src, x⟩ h s b ⦃ r => BestRel r.best
      (JavaScript.Checks.step e a ⟨n, Full.CheckCursor.path fs⟩) ∧ True ⦄
    rw [Seedbed_typescriptParserFullCheck_stackView.visit]
    apply WP.spec_bind (all.header node)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [JavaScript.Checks.step, JavaScript.Checks.atVisit, Full.firstIssue_append, single]
    apply WP.spec_bind (flow_spec all node hdr path e bytes kind)
    intro control first
    apply WP.spec_bind (check.jump.duplicate_in_scope_spec src all node path e bytes true)
    intro label found
    have recorded := record_key (p := parser.full.checked.DUPLICATE_LABEL)
      (c := Full.JumpCheck.duplicate)
      (v := JavaScript.Checks.labelVisit ⟨n, Full.CheckCursor.path fs⟩) (env := e)
      (by
        apply JavaScript.shared_key
        unfold parser.full.checked.DUPLICATE_LABEL
        rw [Full.checkAlternatives, List.getElem?_map, show (11#usize).val = 11 by rfl,
          Full.JumpCheck.duplicate_index]
        rfl)
      found first
    rw [show parser.full.checked.DUPLICATE_LABEL.val = 11 by
      unfold parser.full.checked.DUPLICATE_LABEL; rfl] at recorded
    apply WP.spec_bind recorded
    intro labeled withLabel
    apply WP.spec_bind (check.directives.strict_parameter_spec all node hdr path)
    intro parameter restricted
    have raw : parameter.map specSpan =
        JavaScript.Checks.strictParameter.run e ⟨n, Full.CheckCursor.path fs⟩ := by
      rw [JavaScript.Checks.strictParameter]
      dsimp only
      rw [bytes]
      exact restricted
    have selected := record_key (p := parser.full.checked.DIRECTIVE_PARAMETER)
      (c := JavaScript.Checks.strictParameter) (v := ⟨n, Full.CheckCursor.path fs⟩) (env := e)
      (by unfold parser.full.checked.DIRECTIVE_PARAMETER; exact JavaScript.Checks.directive_key)
      raw withLabel
    rw [show parser.full.checked.DIRECTIVE_PARAMETER.val = 0 by
      unfold parser.full.checked.DIRECTIVE_PARAMETER; rfl] at selected
    apply WP.spec_bind selected
    intro syntaxBest withParameter
    apply WP.spec_bind (strict_names_spec (x := x) all node hdr path e bytes kind external)
    intro names strictHit
    apply WP.spec_bind (earlier_for_spec withParameter strictHit)
    intro afterStrict withNames
    apply WP.spec_bind (private_names_spec all node hdr path e bytes)
    intro fields fieldHit
    apply WP.spec_bind (earlier_for_spec withNames fieldHit)
    intro afterFields withFields
    apply WP.spec_bind (check.class_private.scope.violation_spec all hdr path)
    intro binding resolved
    have recordedScope := record_at (p := PRIVATE_SCOPE) (rule := .private_name)
      (alt := ⟨"hash", by decide⟩) (by unfold PRIVATE_SCOPE; exact JavaScript.Checks.private_key)
      resolved withFields
    rw [show PRIVATE_SCOPE.val = 360 by unfold PRIVATE_SCOPE; rfl, ← bytes] at recordedScope
    apply WP.spec_bind recordedScope
    intro afterScope withScope
    apply WP.spec_bind (module_syntax.issue_spec all node hdr (Full.CheckCursor.path fs))
    intro decl second
    apply WP.spec_bind (earlier_for_spec withScope second)
    intro candidate joint
    apply WP.spec_bind (earlier_for_spec best joint)
    intro r win
    exact (WP.spec_ok _).mpr ⟨win, trivial⟩

private theorem walk_spec (src : Slice U8) (x : source.SourceFile) (limit : Usize)
    {kind : FileKind} {base : SourceType} {f : JavaScript.File} {tr : Initial.Derivation}
    (valid : x.Valid (specSource src) kind base f tr) :
    walk Seedbed_typescriptParserFullCheck_stackView ⟨src, x⟩ limit ⦃ r =>
      PostFor JavaScript.checkAlternatives limit.val
        ((JavaScript.tree (specSource src) f).visits [])
        (JavaScript.Checks.check (JavaScript.Checks.env (specSource src) kind.spec base.spec)
          (JavaScript.tree (specSource src) f)) r ⦄ := by
  obtain ⟨loop, unroll, eq⟩ := walk_generates
    Seedbed_typescriptParserFullCheck_stackView ⟨src, x⟩ limit
  have schema : x.storage.source_kind.spec =
      (JavaScript.Checks.env (specSource src) kind.spec base.spec).kind := by
    rw [valid.schema, JavaScript.Checks.env, ← valid.mode]
    cases x.storage.parser.mode <;> rfl
  have external : (x.goal.spec == .module) =
      (JavaScript.Checks.env (specSource src) kind.spec base.spec).externalModule := by
    rw [valid.sourceType]
    rfl
  rw [eq, ← JavaScript.Checks.cursor]
  exact walk_for_spec unroll
    (sound (x := x) (complete (specSource src) x.storage) _ rfl schema external) trivial valid.root

abbrev ReadOutput := core.result.Result source.SourceFile Error

def ReadPost (src : Slice U8) (kind : FileKind) (base : SourceType) (depth limit : Usize) :
    ReadOutput → Prop
  | .Err (.File why) => source.SourcePost src kind base depth (.Err why)
  | .Err .Capacity => ∃ f stop tr,
    JavaScript.parse (specSource src) kind.spec base.spec depth.val = .hit f stop tr ∧
      ∃ v ∈ (JavaScript.tree (specSource src) f).visits [], limit.val < v.path.length
  | .Err (.Violation issue) => ∃ i, issue.RelFor JavaScript.checkAlternatives i ∧
    JavaScript.read (specSource src) kind.spec base.spec depth.val = .violation i
  | .Ok x => ∃ f tr,
    JavaScript.read (specSource src) kind.spec base.spec depth.val =
      .hit f (specSource src).length tr ∧ x.Valid (specSource src) kind base f tr

theorem javascript_read_spec (src : Slice U8) (kind : FileKind) (base : SourceType)
    (depth limit : Usize) (h32 : U32.max < Usize.max) :
    read src kind base depth limit ⦃ r => ReadPost src kind base depth limit r ⦄ := by
  obtain ⟨raw, eq, post⟩ := parser.file.result_of_spec
    (source.javascript_parse_source_file_spec src kind base depth h32)
  rw [read, eq, Std.bind_ok]
  cases raw with
  | Err error => exact (WP.spec_ok _).mpr post
  | Ok x =>
    obtain ⟨f, tr, hit, valid⟩ := post
    apply WP.spec_bind (walk_spec src x limit valid)
    rintro (best | ⟨⟩) good
    · obtain ⟨win, _⟩ := good
      cases found : JavaScript.Checks.check (JavaScript.Checks.env (specSource src) kind.spec base.spec)
          (JavaScript.tree (specSource src) f) with
      | none =>
        rw [found] at win
        cases win
        refine (WP.spec_ok _).mpr ⟨f, tr, ?_, valid⟩
        exact JavaScript.checked_hit.mpr ⟨hit, found⟩
      | some i =>
        rw [found] at win
        cases win with
        | some rel =>
          refine (WP.spec_ok _).mpr ⟨i, rel, ?_⟩
          exact JavaScript.checked_violation.mpr ⟨_, _, _, hit, found⟩
    · exact (WP.spec_ok _).mpr ⟨_, _, _, hit, good⟩

private theorem file_limit {src : Slice U8} {why : dispatch.StageError} {f stop tr}
    (hit : JavaScript.parse (specSource src) .js .module 128 = .hit f stop tr)
    (post : source.SourcePost src .Js .Module 128#usize (.Err why)) :
    why = .Parse .TooLarge := by
  cases why with
  | Pending => cases post
  | Parse reason =>
    cases reason
    case TooLarge => rfl
    case Miss => cases post
    all_goals
      rw [source.SourcePost] at post
      change JavaScript.parse (specSource src) .js .module 128 = .fail _ at post
      rw [hit] at post
      cases post

theorem javascript_import_type_spec (src : Slice U8)
    (bytes : specSource src = JavaScript.ModuleExamples.importSource) (h32 : U32.max < Usize.max) :
    read src .Js .Module 128#usize 3#usize ⦃ r =>
      (∃ i, r = .Err (.Violation i) ∧ specSpan i.span = ⟨0, 22⟩ ∧ i.priority.val = 352) ∨
      (r = .Err (.File (.Parse .TooLarge)) ∧
        source.SourcePost src .Js .Module 128#usize (.Err (.Parse .TooLarge))) ⦄ := by
  obtain ⟨f, stop, tr, _, hit, _, _, _, fits⟩ := JavaScript.ModuleExamples.import_result
  rw [← bytes] at hit fits
  have later : JavaScript.ModuleExamples.shape (JavaScript.read (specSource src) .js .module 128) =
      .violation .import_clause "type" ⟨0, 22⟩ 352 := by
    rw [bytes]
    exact JavaScript.FlowExamples.import_type
  apply WP.spec_mono (javascript_read_spec src .Js .Module 128#usize 3#usize h32)
  intro r post
  cases r with
  | Ok x =>
    obtain ⟨_, _, accepted, _⟩ := post
    change JavaScript.read (specSource src) .js .module 128 = .hit _ _ _ at accepted
    rw [accepted] at later
    cases later
  | Err why =>
    cases why with
    | File error =>
      obtain rfl := file_limit hit post
      exact .inr ⟨rfl, post⟩
    | Capacity =>
      obtain ⟨_, _, _, parsed, v, member, large⟩ := post
      change JavaScript.parse (specSource src) .js .module 128 = .hit _ _ _ at parsed
      rw [hit] at parsed
      cases parsed
      exact False.elim (Nat.not_lt_of_le (fits v member) large)
    | Violation issue =>
      obtain ⟨j, rel, result⟩ := post
      change JavaScript.read (specSource src) .js .module 128 = .violation j at result
      rw [result] at later
      obtain ⟨_, _, span, priority⟩ := JavaScript.ModuleExamples.Outcome.violation.inj later
      exact .inl ⟨issue, rfl, rel.span.trans span, rel.priority.trans priority⟩

end seedbed_typescript.parser.full.javascript.checked
