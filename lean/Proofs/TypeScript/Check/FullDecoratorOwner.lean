import Proofs.TypeScript.Check.FullDecoratorSummary
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.decorator_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
    {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem points_eq (t : Tag) :
    points_at_owner t = ok (Full.Decorators.pointsAtOwner t.view) := by
  cases t <;> rfl

private theorem method_eq (t : Tag) : method t = ok (t.view == .methodDeclaration) := by
  cases t <;> rfl

theorem allowed_eq (t : Tag) (a b c : Bool) :
    allowed t a b c = ok (Full.Decorators.allowed t.view a b c) := by
  simp only [allowed.eq_def, accessor_check.class_like_eq, Std.bind_ok]
  cases a <;> cases t <;>
    first
    | rfl
    | simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, Tag.view, Full.Kind.classLike]
      cases b <;> cases c <;> rfl

theorem class_parent_spec {bytes : Source} (all : Complete bytes x)
    (path : (projection bytes x).Path s fs) :
    class_parent x s ⦃ r => r =
      ((Full.CheckCursor.path fs).drop 1).head?.any (·.parent.kind.classLike) ⦄ := by
  rw [class_parent]
  apply WP.spec_bind (signatures.parent_spec path 1#usize)
  intro got found
  change ChildView bytes x got
    (((Full.CheckCursor.path fs).drop 1).head?.map Full.Ancestor.parent) at found
  generalize ((Full.CheckCursor.path fs).drop 1).head? = a at found ⊢
  cases a with
  | none =>
    cases found
    exact (WP.spec_ok _).mpr rfl
  | some a =>
    change ChildView bytes x got (some a.parent) at found
    cases found with
    | some present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      dsimp only
      rw [accessor_check.class_like_eq, hdr.tag]
      exact (WP.spec_ok _).mpr rfl

theorem placement_spec {env : Full.CheckEnv} {owner : Full.Node} {info : Header}
    {span : text.Span} (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    (hdr : HeaderRel info owner) (hs : specSpan span = n.span) :
    placement src x span info (owner.hasRole "body") ⦃ r => Found r
      (Full.Decorators.placement env n owner) ⦄ := by
  simp only [placement, points_eq, method_eq, Std.bind_ok, hdr.tag, Full.Decorators.placement]
  have start : (if Full.Decorators.pointsAtOwner owner.kind then ok info.span.start
      else ok span.start) ⦃ r => r.val = if Full.Decorators.pointsAtOwner owner.kind
        then owner.span.start else n.span.start ⦄ := by
    split
    · exact (WP.spec_ok _).mpr (congrArg Span.start hdr.span)
    · exact (WP.spec_ok _).mpr (congrArg Span.start hs)
  apply WP.spec_bind start
  intro start pos
  apply WP.spec_bind (operand.token_at_spec src x start env bytes kind)
  intro got eq
  rw [← pos, ← eq]
  cases got with
  | none => exact (WP.spec_ok _).mpr .none
  | some range =>
    have other := method_check.report_spec (marks.emit_placement_spec range _ rfl)
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    by_cases word : (owner.kind == .methodDeclaration) = true
    · cases owner.hasRole "body"
      · simp only [word, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact method_check.report_spec (marks.emit_overload_spec range _ rfl)
      · simp only [word, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact other
    · simp only [word, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact other

private theorem grouped_eq (t : Tag) :
    grouped t = ok (t.view == .parenthesizedExpression) := by
  cases t <;> rfl

private theorem expression_spec {env : Full.CheckEnv} (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    expression src x h ⦃ r => Found r (Full.Decorators.expression env n) ⦄ := by
  rw [expression, Full.Decorators.expression]
  apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression") all incoming rfl)
  intro got rel
  generalize n.atRole "expression" = e at rel ⊢
  cases rel with
  | none => exact (WP.spec_ok _).mpr .none
  | @some k e present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [grouped_eq, hdr.tag, Std.bind_ok, Option.bind_eq_bind, Option.bind_some]
    rcases Bool.eq_false_or_eq_true (e.kind == .parenthesizedExpression) with g | g
    · simp only [g, bne, Bool.not_true, Bool.false_and, ↓reduceIte]
      exact (WP.spec_ok _).mpr .none
    · simp only [g, bne, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (name_chain.valid_spec all present .Decorator)
      intro b good
      change b = Full.decoratorChain true e at good
      rw [← good]
      cases b with
      | true => exact (WP.spec_ok _).mpr .none
      | false =>
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, guard, Option.pure_def,
          Option.bind_some]
        apply WP.spec_bind (operand.span_spec src all present env bytes kind)
        intro r found
        rw [← found]
        cases r with
        | none => exact (WP.spec_ok _).mpr .none
        | some raw => exact method_check.report_spec (marks.emit_expression_spec raw _ rfl)

theorem consistent_spec {env : Full.CheckEnv} {span : text.Span}
    (all : Complete (specSource src) x) (incoming : At (specSource src) x h n)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    (hs : specSpan span = n.span) (st : State) :
    consistent src x h span st ⦃ r => Found r
      (Full.Decorators.consistent env n (Full.Decorators.done st.view)) ⦄ := by
  have next := expression_spec all incoming bytes kind
  obtain ⟨⟨bad, exported, first⟩, closed, later, blocked⟩ := st
  rw [consistent, Full.Decorators.consistent]
  cases bad with
  | true => exact method_check.report_spec (marks.emit_placement_spec span _ hs)
  | false =>
    cases exported with
    | false => exact next
    | true =>
      have rest :
          (if later then do
            let i ← marks.emit_placement span
            ok (some i)
          else expression src x h) ⦃ r => Found r (if later
            then some (⟨"placement", by decide⟩, n.span) else Full.Decorators.expression env n) ⦄ := by
        cases later
        · exact next
        · exact method_check.report_spec (marks.emit_placement_spec span _ hs)
      cases first with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
        cases later <;> exact rest
      | some head =>
        cases head
        · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
          cases later <;> exact rest
        · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
          exact method_check.report_spec (marks.emit_export_sides_spec span _ hs)

end seedbed_typescript.check.decorator_check
