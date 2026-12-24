import Proofs.TypeScript.Check.FullHeritagePrior
import Proofs.TypeScript.Check.FullOperandScan
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.heritage_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

def Stage.view : Stage → Full.Heritage.Stage
  | .RepeatExtends => .repeatExtends
  | .LateExtends => .lateExtends
  | .RepeatImplements => .repeatImplements
  | .InterfaceImplements => .interfaceImplements
  | .OneBase => .oneBase
  | .Common => .common

private theorem stage_spec (tag : Tag) (word : Bool) (seen : Prior) :
    stage tag word seen ⦃ r => r.view = Full.Heritage.stage tag.view word seen.view ⦄ := by
  simp only [stage, accessor_check.class_like_eq, interface_eq, Std.bind_ok,
    Full.Heritage.stage, Prior.view]
  obtain ⟨repeated, any⟩ := seen
  by_cases a : tag.view.classLike = true <;>
    by_cases b : (tag.view == .interfaceDeclaration) = true <;>
    cases word <;> cases repeated <;> cases any <;>
    simp only [a, b, Bool.false_eq_true, ↓reduceIte] <;> exact (WP.spec_ok _).mpr rfl

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
    {env : Full.CheckEnv} {m : ListMeta} {xs : Initial.Items Full.Node} {lead : Lead}

private theorem common_spec (shape : specSpan m.span = xs.span)
    (count : m.count.val = xs.values.length) (trailing : m.trailing_comma = xs.trailingComma) :
    common m ⦃ r => Found r (Full.Heritage.common xs) ⦄ := by
  rw [common, Full.Heritage.common, trailing]
  cases xs.trailingComma with
  | true =>
    apply WP.spec_bind (angle_list.previous_spec m.span.stop)
    intro start eq
    rw [← shape]
    apply method_check.report_spec
    refine marks.emit_trailing_comma_spec ⟨start, m.span.stop⟩ _ ?_
    exact congrArg (fun p => Span.mk p m.span.stop.val) eq
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · have nil : xs.values = [] := List.length_eq_zero_iff.mp (by scalar_tac)
      rw [nil, ← shape]
      exact method_check.report_spec (marks.emit_empty_spec ⟨m.span.start, m.span.start⟩ _ rfl)
    · have nonempty : xs.values.isEmpty = false := by
        cases eq : xs.values with
        | nil => rw [eq, List.length_nil] at count; scalar_tac
        | cons => rfl
      rw [nonempty]
      exact (WP.spec_ok _).mpr .none

private theorem one_base_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x lead.node n)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    (cl : n.kind = .heritageClause)
    (shape : specSpan m.span = xs.span) (count : m.count.val = xs.values.length)
    (trailing : m.trailing_comma = xs.trailingComma) (children : n.childrenAt "types" = xs.values) :
    one_base src x lead.node m ⦃ r => Found r
      (Full.Heritage.finish env lead.start.val xs .oneBase) ⦄ := by
  rw [one_base, Full.Heritage.finish]
  apply WP.spec_bind (children_spec (k := 1#usize) (role := "types") all incoming
    (by rw [cl]; rfl) 1#usize)
  intro answer rel
  rw [children] at rel
  change ChildView (specSource src) x answer xs.values[1]? at rel
  generalize xs.values[1]? = base at rel ⊢
  cases rel with
  | none => exact common_spec shape count trailing
  | some present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    apply WP.spec_bind (operand.token_at_spec src x info.span.start env bytes kind)
    intro tok eq
    dsimp only
    rw [← hdr.span]
    change _ ⦃ r => Found r ((Full.OperandCheck.tokenAt env info.span.start.val).map
      fun t => (⟨"multiple_bases", by decide⟩, t)) ⦄
    rw [← eq]
    cases tok with
    | none => exact (WP.spec_ok _).mpr .none
    | some span => exact method_check.report_spec (marks.emit_multiple_bases_spec span _ rfl)

private theorem finish_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x lead.node n)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    (cl : n.kind = .heritageClause)
    (shape : specSpan m.span = xs.span) (count : m.count.val = xs.values.length)
    (trailing : m.trailing_comma = xs.trailingComma) (children : n.childrenAt "types" = xs.values)
    (action : Stage) :
    finish src x lead m action ⦃ r => Found r
      (Full.Heritage.finish env lead.start.val xs action.view) ⦄ := by
  rw [finish.eq_def]
  cases action with
  | OneBase => exact one_base_spec all incoming bytes kind cl shape count trailing children
  | Common => exact common_spec shape count trailing
  | RepeatExtends =>
    rw [Full.Heritage.finish.eq_def, ← shape]
    exact method_check.report_spec
      (marks.emit_repeat_extends_spec ⟨lead.start, m.span.start⟩ _ rfl)
  | LateExtends =>
    rw [Full.Heritage.finish.eq_def, ← shape]
    exact method_check.report_spec
      (marks.emit_late_extends_spec ⟨lead.start, m.span.start⟩ _ rfl)
  | RepeatImplements =>
    rw [Full.Heritage.finish.eq_def, ← shape]
    exact method_check.report_spec
      (marks.emit_repeat_implements_spec ⟨lead.start, m.span.start⟩ _ rfl)
  | InterfaceImplements =>
    rw [Full.Heritage.finish.eq_def, ← shape]
    exact method_check.report_spec
      (marks.emit_interface_implements_spec ⟨lead.start, m.span.start⟩ _ rfl)

theorem clause_spec {outer : Handle} {a : Full.Node} (all : Complete (specSource src) x)
    (incoming : At (specSource src) x lead.node n)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    (cl : n.kind = .heritageClause) (itemsEq : n.itemsAt "types" = some xs)
    (parent : At (specSource src) x outer a) :
    clause src x lead outer ⦃ r => Found r (Full.Heritage.finish env lead.start.val xs
      (Full.Heritage.stage a.kind lead.word (Full.Heritage.prior lead.start.val lead.word
        Full.Heritage.empty (a.childrenAt "heritageClauses")))) ⦄ := by
  rw [clause]
  apply WP.spec_bind (all.header parent)
  rintro _ ⟨owner, rfl, hdr⟩
  apply WP.spec_bind (many_spec (k := 1#usize) (role := "types") all incoming
    (by rw [cl]; rfl))
  rintro _ ⟨listInfo, vs, rfl, hvs, seq, shape, count, trailing⟩
  obtain rfl := Option.some.inj (hvs.symm.trans itemsEq)
  rw [seq] at count
  apply WP.spec_bind (earlier_clauses_spec all parent lead.start lead.word)
  intro prior eq
  apply WP.spec_bind (stage_spec owner.tag lead.word prior)
  intro action done
  rw [hdr.tag, eq] at done
  rw [← done]
  exact finish_spec all incoming bytes kind cl shape count trailing seq action

end seedbed_typescript.check.heritage_check
