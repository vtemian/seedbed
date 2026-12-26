import Proofs.TypeScript.Check.FullVariableList
import Proofs.TypeScript.Check.FullLoopAwait
import Proofs.TypeScript.Check.FullJumpKey
import Proofs.TypeScript.Check.FullOperandScan
import Proofs.TypeScript.Parser.FullCheckListLoop
import Spec.TypeScript.Full.CheckResourceRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.variable_context

open Spec.TypeScript
open parser.full check_stack check_view source_file

def Hits.view (hits : Hits) : Full.ResourceCheck.Result :=
  ⟨hits.unblocked.map specSpan, hits.resource_modifiers.map specSpan,
    hits.await_using.map specSpan, hits.static_resource.map specSpan⟩

private theorem lexical_eq {info : Header} {n : Full.Node} (hdr : HeaderRel info n) :
    lexical info = ok (Full.ResourceCheck.lexical n.flags.declarationKind) := by
  rw [lexical, ← variable_list.kind_eq hdr]
  cases info.flags.declaration with
  | none => rfl
  | some kind => cases kind <;> rfl

private theorem waits_eq {info : Header} {n : Full.Node} (hdr : HeaderRel info n) :
    waits info = ok (Full.ResourceCheck.waits n) := by
  rw [waits, Full.ResourceCheck.waits, ← variable_list.kind_eq hdr]
  cases info.flags.declaration with
  | none => rfl
  | some kind => cases kind <;> rfl

private theorem branch_eq (t : Tag) :
    branch t = ok (t.view == .ifStatement || t.view == .withStatement) := by
  cases t <;> rfl

private theorem forbidden_eq (t : Tag) :
    forbidden t = ok (Full.ResourceCheck.forbidden t.view) := by
  cases t <;> rfl

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node} {s : Stack}
    {fs : List Full.CheckCursor.Frame}

private theorem single_loop_spec (all : Complete src x) (path : (projection src x).Path s fs)
    (i : Usize) :
    single_loop x s i ⦃ r => r =
      Full.ResourceCheck.single ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [single_loop]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    apply WP.spec_bind (signatures.parent_spec path i)
    rw [List.drop_eq_getElem_cons inside, Full.ResourceCheck.single, List.head?_cons,
      Option.map_some]
    generalize (Full.CheckCursor.path fs)[i.val] = ancestor
    intro owner found
    cases found with
    | some present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      simp only [jump.labeled_eq, jump.iteration_eq, branch_eq, hdr.tag, Std.bind_ok,
        Full.ResourceCheck.body]
      cases ancestor.parent.kind == .labeledStatement with
      | true =>
        simp only [↓reduceIte]
        step as ⟨j, hj⟩
        rw [← hj]
        exact single_loop_spec all path j
      | false =>
        rw [Bool.or_assoc]
        cases ancestor.parent.kind.iteration <;> exact (WP.spec_ok _).mpr rfl
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
termination_by (Full.CheckCursor.path fs).length - i.val
decreasing_by scalar_decr_tac

theorem single_spec (all : Complete src x) (path : (projection src x).Path s fs) :
    single x s ⦃ r => r = Full.ResourceCheck.single (Full.CheckCursor.path fs) ⦄ :=
  single_loop_spec all path 0#usize

private def scanLoop (x : SourceFile) (h : Handle) : ListLoop Unit (Option text.Span) where
  run i _ := modifier_loop i x h
  done _ _ := ok none
  body i _ k := do
    let found ← header x k
    match found with
    | none =>
      let j ← i + 1#usize
      modifier_loop j x h
    | some info =>
      let bad ← forbidden info.tag
      if bad then ok (some info.span)
      else
        let j ← i + 1#usize
        modifier_loop j x h

private theorem unroll (x : SourceFile) (h : Handle) : (scanLoop x h).Unroll x h 0#usize := by
  intro i st
  simp only [scanLoop]
  rw [modifier_loop]
  rfl

private theorem modifier_spec (all : Complete src x) (node : At src x h n)
    (on : n.kind = .variableStatement) :
    modifier x h ⦃ r => r.map specSpan =
      Full.ResourceCheck.modifier (n.childrenAt "modifiers") ⦄ := by
  rw [modifier]
  have pos : (n.kind.layout.map Full.Slot.name)[(0#usize).val]? = some "modifiers" := by
    rw [on]
    rfl
  let goal := Full.ResourceCheck.modifier (n.childrenAt "modifiers")
  refine ListLoop.correct (scanLoop x h) all node pos (unroll x h)
    (fun _ _ ps => Full.ResourceCheck.modifier ps = goal)
    (fun r => r.map specSpan = goal) ?_ ?_ 0#usize () rfl
  · intro i st eq
    exact (WP.spec_ok _).mpr eq
  · intro i st k v vs eq present room again
    simp only [scanLoop]
    rw [Full.ResourceCheck.modifier, List.find?_cons] at eq
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [forbidden_eq, hdr.tag, Std.bind_ok]
    cases bad : Full.ResourceCheck.forbidden v.kind with
    | true =>
      rw [bad] at eq
      exact (WP.spec_ok _).mpr ((congrArg some hdr.span).trans eq)
    | false =>
      rw [bad] at eq
      simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨j, move⟩
      exact again j () move eq

private theorem declared_in_spec (all : Complete src x) (node : At src x h n)
    (path : (projection src x).Path s fs) (on : n.kind = .variableStatement)
    (span : text.Span) (eq : specSpan span = n.span) :
    declared_in x h s span ⦃ r => r.view =
      Full.ResourceCheck.declared n (Full.CheckCursor.path fs) ⦄ := by
  rw [declared_in, Full.ResourceCheck.declared]
  apply WP.spec_bind (roles.read_spec (key := 30#usize) (role := "declarationList") all node rfl)
  intro got found
  generalize n.atRole "declarationList" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some info xs hdr =>
    have first : (do
        let b ← lexical info
        if b then do
          let b1 ← single x s
          if b1 then ok (some span) else ok none
        else ok none) ⦃ r => r.map specSpan =
          if Full.ResourceCheck.lexical xs.flags.declarationKind &&
            Full.ResourceCheck.single (Full.CheckCursor.path fs) then some n.span else none ⦄ := by
      rw [lexical_eq hdr, Std.bind_ok]
      cases Full.ResourceCheck.lexical xs.flags.declarationKind with
      | false => exact (WP.spec_ok _).mpr rfl
      | true =>
        have loop := single_loop_spec all path 0#usize
        rw [show (0#usize).val = 0 from rfl, List.drop_zero] at loop
        apply WP.spec_bind loop
        rintro _ rfl
        cases Full.ResourceCheck.single (Full.CheckCursor.path fs)
        · exact (WP.spec_ok _).mpr rfl
        · exact (WP.spec_ok _).mpr (congrArg some eq)
    have second : (do
        let b ← variable_list.declared info
        if b then modifier x h else ok none) ⦃ r => r.map specSpan =
          if Full.ResourceCheck.resource xs.flags.declarationKind then
            Full.ResourceCheck.modifier (n.childrenAt "modifiers") else none ⦄ := by
      rw [variable_list.declared_eq hdr, Std.bind_ok]
      change (if Full.ResourceCheck.resource xs.flags.declarationKind then _ else _) ⦃ _ ⦄
      cases Full.ResourceCheck.resource xs.flags.declarationKind with
      | false => exact (WP.spec_ok _).mpr rfl
      | true => exact modifier_spec all node on
    dsimp only
    rw [lexical_eq hdr, Std.bind_ok] at first ⊢
    apply WP.spec_bind first
    intro a left
    rw [variable_list.declared_eq hdr, Std.bind_ok] at second ⊢
    apply WP.spec_bind second
    intro b right
    rw [← left, ← right]
    simp only [empty, Std.bind_ok]
    exact (WP.spec_ok _).mpr rfl

private theorem placed_spec (all : Complete src x) (path : (projection src x).Path s fs) :
    placed x s ⦃ r => r = Full.ResourceCheck.placed (Full.CheckCursor.path fs) ⦄ := by
  rw [placed, Full.ResourceCheck.placed]
  apply WP.spec_bind (signatures.owner_spec path)
  intro owner found
  generalize (Full.CheckCursor.path fs).head?.map Full.Ancestor.parent = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some _ parent present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [variable_list.for_in_eq, variable_list.statement_eq, hdr.tag, Std.bind_ok]
    cases parent.kind == .forInStatement with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      cases parent.kind == .variableStatement with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
        exact (WP.spec_ok _).mpr rfl
      | true =>
        apply WP.spec_bind (variable_list.in_clause_spec all path)
        rintro _ rfl
        change ok _ ⦃ r => r = !(Full.VariableCheck.clause (Full.CheckCursor.path fs)) ⦄
        cases Full.VariableCheck.clause (Full.CheckCursor.path fs) <;>
          exact (WP.spec_ok _).mpr rfl

private theorem waiting_spec (bytes : Slice U8) (all : Complete (specSource bytes) x)
    (path : (projection (specSource bytes) x).Path s fs) {info : Header}
    (hdr : HeaderRel info n) (env : Full.CheckEnv) (text : env.src = specSource bytes)
    (kind : x.source_kind.spec = env.kind) (external : x.external.isSome = env.externalModule) :
    waiting bytes x s info ⦃ r => r.view =
      Full.ResourceCheck.waiting env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [waiting, waits_eq hdr, Std.bind_ok, Full.ResourceCheck.waiting, signatures.ambient_eq hdr]
  dsimp only
  cases Full.ResourceCheck.waits n with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    cases n.flags.ambient with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      apply WP.spec_bind (placed_spec all path)
      rintro _ rfl
      cases Full.ResourceCheck.placed (Full.CheckCursor.path fs) with
      | false => exact (WP.spec_ok _).mpr rfl
      | true =>
        apply WP.spec_bind (flow.boundary_spec all path)
        intro scope eq
        rw [loop_head.static_block_eq, eq, Std.bind_ok]
        change (if Full.LoopCheck.inside (Full.CheckCursor.path fs) then _ else _) ⦃ _ ⦄
        cases Full.LoopCheck.inside (Full.CheckCursor.path fs) with
        | true =>
          rw [← hdr.span]
          simp only [empty, ↓reduceIte, Std.bind_ok]
          exact (WP.spec_ok _).mpr rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
          rw [loop_head.await_eq hdr]
          apply WP.spec_bind (loop_head.restricted_spec all path env external n)
          rintro _ rfl
          cases Full.LoopCheck.restricted env ⟨n, Full.CheckCursor.path fs⟩ with
          | false => exact (WP.spec_ok _).mpr rfl
          | true =>
            simp only [↓reduceIte]
            rw [← hdr.span]
            apply WP.spec_bind (operand.token_at_spec bytes x info.span.start env text kind)
            intro word eq
            change (_ : Result Hits) ⦃ r => r.view = ⟨none, none,
              Full.OperandCheck.tokenAt env info.span.start.val, none⟩ ⦄
            rw [← eq]
            simp only [empty, Std.bind_ok]
            exact (WP.spec_ok _).mpr rfl

theorem check_variable_context_using (bytes : Slice U8)
    (all : Complete (specSource bytes) x) (seen : At (specSource bytes) x h n)
    (path : (projection (specSource bytes) x).Path s fs)
    (env : Full.CheckEnv) (text : env.src = specSource bytes)
    (kind : x.source_kind.spec = env.kind) (external : x.external.isSome = env.externalModule) :
    check_variable_context bytes x h s ⦃ r =>
      r.view = Full.ResourceCheck.result env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_variable_context, Full.ResourceCheck.result_eq, Full.ResourceCheck.evaluate]
  apply WP.spec_bind (all.header seen)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [variable_list.statement_eq, variable_list.list_eq, hdr.tag, Std.bind_ok]
  by_cases on : n.kind = .variableStatement
  · rw [beq_iff_eq.mpr on]
    exact declared_in_spec all seen path on info.span hdr.span
  · rw [beq_eq_false_iff_ne.mpr on]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases n.kind == .variableDeclarationList with
    | false => exact (WP.spec_ok _).mpr rfl
    | true => exact waiting_spec bytes all path hdr env text kind external

end seedbed_typescript.check.variable_context
