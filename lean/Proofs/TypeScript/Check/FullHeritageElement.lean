import Proofs.TypeScript.Check.FullHeritagePrior
import Proofs.TypeScript.Check.FullOperand
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.heritage_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open signatures

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
    {env : Full.CheckEnv} {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem policy_eq (t : Tag) (word : Bool) :
    policy t word = ok (Full.Heritage.policy t.view word) := by
  have outer : interface t = ok (t.view == .interfaceDeclaration) := by cases t <;> rfl
  simp only [policy, accessor_check.class_like_eq, outer, Std.bind_ok, Full.Heritage.policy]
  by_cases a : t.view.classLike = true <;>
    by_cases b : (t.view == .interfaceDeclaration) = true <;> cases word <;>
    simp only [a, b, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
      Bool.true_and, Bool.false_and]

private theorem import_eq (t : Tag) :
    import_tag t = ok (t.view == .importKeyword) := by
  cases t <;> rfl

private theorem context_spec {bytes : Source} (all : Complete bytes x)
    (path : (projection bytes x).Path s fs) :
    context x s ⦃ r => r = Full.Heritage.context (Full.CheckCursor.path fs) ⦄ := by
  rw [context]
  apply WP.spec_bind (owner_spec path)
  intro got found
  have rest := parent_spec path 1#usize
  generalize Full.CheckCursor.path fs = ancestors at found rest ⊢
  cases ancestors with
  | nil =>
    cases found
    exact (WP.spec_ok _).mpr rfl
  | cons a tail =>
    change ChildView bytes x got (some a.parent) at found
    cases found with
    | some cl =>
      apply WP.spec_bind rest
      intro next rel
      cases tail with
      | nil =>
        cases rel
        exact (WP.spec_ok _).mpr rfl
      | cons b ancestors =>
        change ChildView bytes x next (some b.parent) at rel
        cases rel with
        | some parent =>
          apply WP.spec_bind (all.header cl)
          rintro _ ⟨clauseHeader, rfl, tag⟩
          apply WP.spec_bind (keyword_spec all cl tag.tag)
          rintro _ rfl
          rw [Full.Heritage.context]
          cases Full.Heritage.keyword a.parent with
          | none => exact (WP.spec_ok _).mpr rfl
          | some w =>
            apply WP.spec_bind (all.header parent)
            rintro _ ⟨outer, rfl, hdr⟩
            simp only [policy_eq, hdr.tag]
            exact (WP.spec_ok _).mpr rfl

private theorem report_spec {info : Header} (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (hdr : HeaderRel info n)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    (implementation : Bool) :
    report src x h info.flags.optional_chain implementation ⦃ r => Found r
      (Full.Heritage.report env n implementation) ⦄ := by
  have opt : info.flags.optional_chain = n.flags.optionalChain :=
    congrArg Full.Flags.optionalChain hdr.flags
  obtain ⟨_, valid, agrees⟩ := parser.file.result_of_spec (name_chain.valid_spec all incoming .Entity)
  change _ = n.entityNameExpression at agrees
  rw [agrees] at valid
  rw [report, opt, Full.Heritage.report]
  obtain ⟨value, read, span⟩ := parser.file.result_of_spec
    (operand.span_spec src all incoming env bytes kind)
  simp only [valid, read, ← span, Std.bind_ok]
  cases value with
  | none =>
    cases n.flags.optionalChain <;> cases n.entityNameExpression <;>
      exact (WP.spec_ok _).mpr .none
  | some raw =>
    have hit : (if implementation then do
        let i ← marks.emit_implements_name raw
        ok (some i)
      else do
        let i ← marks.emit_extends_name raw
        ok (some i)) ⦃ r => Found r (if implementation
          then some (⟨"implements_name", by decide⟩, specSpan raw)
          else some (⟨"extends_name", by decide⟩, specSpan raw)) ⦄ := by
      cases implementation
      · exact method_check.report_spec (marks.emit_extends_name_spec raw _ rfl)
      · exact method_check.report_spec (marks.emit_implements_name_spec raw _ rfl)
    cases n.flags.optionalChain <;> cases n.entityNameExpression
    · exact hit
    · exact (WP.spec_ok _).mpr .none
    · exact hit
    · exact hit

theorem element_spec {range : text.Span} (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (path : (projection (specSource src) x).Path s fs)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    (applied : n.kind = .expressionWithTypeArguments) (span : specSpan range = n.span) :
    element src x h s range ⦃ r => Found r
      ((n.atRole "expression").bind (Full.Heritage.element env ⟨n, Full.CheckCursor.path fs⟩)) ⦄ := by
  rw [element]
  apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression") all incoming rfl)
  intro expr rel
  generalize n.atRole "expression" = e at rel ⊢
  cases rel with
  | none => exact (WP.spec_ok _).mpr .none
  | @some k v present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    have follow : (do
        let found ← context x s
        match found with
        | none => ok none
        | some code =>
          report src x k info.flags.optional_chain code)
        ⦃ r => Found r ((Full.Heritage.context (Full.CheckCursor.path fs)).bind
          (Full.Heritage.report env v)) ⦄ := by
      apply WP.spec_bind (context_spec all path)
      rintro _ rfl
      cases Full.Heritage.context (Full.CheckCursor.path fs) with
      | none => exact (WP.spec_ok _).mpr .none
      | some code => exact report_spec all present hdr bytes kind code
    simp only [import_eq, hdr.tag, Std.bind_ok, Option.bind_some, Full.Heritage.element]
    cases v.kind == .importKeyword with
    | false => exact follow
    | true =>
      apply WP.spec_bind (group_spec (k := 1#usize) (role := "typeArguments") all incoming
        (by rw [applied]; rfl))
      intro got items
      generalize n.itemsAt "typeArguments" = list at items ⊢
      cases items with
      | none => exact follow
      | some _ _ _ => exact method_check.report_spec (marks.emit_invalid_import_spec range _ span)

end seedbed_typescript.check.heritage_check
