import Proofs.TypeScript.Check.FullTupleOrder
import Spec.TypeScript.Full.CheckTupleRank
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.tuple

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

def Hits.Rel (hits : Hits) (env : Full.CheckEnv) (v : Full.Visit) : Prop :=
  hits.required.map specSpan = Full.TupleCheck.required.run env v ∧
  hits.repeated.map specSpan = Full.TupleCheck.repeated.run env v ∧
  hits.after_rest.map specSpan = Full.TupleCheck.afterRest.run env v ∧
  hits.optional_rest.map specSpan = Full.TupleCheck.optional.run env v ∧
  hits.trailing.map specSpan = Full.TupleCheck.trailing.run env v ∧
  hits.misplaced.map specSpan = Full.TupleCheck.misplaced.run env v

private theorem slots_spec {issue : Option Problem} {opt : Option text.Span}
    {env : Full.CheckEnv} {v : Full.Visit}
    (main : issue.map Problem.view = Full.tupleIssue env v)
    (extra : opt.map specSpan = Full.optionalRest env v) :
    slots issue opt ⦃ r => r.Rel env v ⦄ := by
  obtain ⟨a, b, c, d, e, f⟩ := Full.TupleCheck.pick_eq env v
  unfold Hits.Rel
  rw [a, b, c, d, e, f, ← main, ← extra]
  cases issue with
  | none => exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some p => cases p <;> exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

private theorem optional_rest_spec (all : Complete src x) (node : At src x h n)
    (on : n.kind = .namedTupleMember) (env : Full.CheckEnv) (path : List Full.Ancestor)
    {info : Header} (hdr : HeaderRel info n) :
    optional_rest x h info.tag info.span ⦃ r => r.map specSpan = Full.optionalRest env ⟨n, path⟩ ⦄ := by
  rw [optional_rest, Full.TupleCheck.optional_eq]
  dsimp only
  apply WP.spec_bind (rest_member_spec all node hdr.tag)
  rintro _ rfl
  cases dots : Full.restMember n with
  | false =>
    apply (WP.spec_ok _).mpr
    simp
  | true =>
    apply WP.spec_bind (optional_member_spec all node hdr.tag)
    rintro _ rfl
    cases question : Full.TupleCheck.optionalMember n <;>
      apply (WP.spec_ok _).mpr <;> simp [on, hdr.span]

theorem check_tuple_check_using (all : Complete src x) (node : At src x h n)
    (env : Full.CheckEnv) (path : List Full.Ancestor) :
    check_tuple_check x h ⦃ r => r.Rel env ⟨n, path⟩ ⦄ := by
  rw [check_tuple_check]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [tuple_eq, named_eq, hdr.tag, Std.bind_ok, beq_iff_eq]
  by_cases root : n.kind = .tupleType
  · rw [ite_eq_left root]
    apply WP.spec_bind (order_spec all node)
    intro got found
    apply slots_spec
    · simpa [Full.TupleCheck.issue_eq, root] using found
    · simp [Full.TupleCheck.optional_eq, root]
  rw [ite_eq_right root]
  by_cases on : n.kind = .namedTupleMember
  · rw [ite_eq_left on]
    apply WP.spec_bind (optional_rest_spec all node on env path hdr)
    intro extra opt
    apply WP.spec_bind (bad_type_spec all node on)
    intro issue main
    apply slots_spec _ opt
    simpa [Full.TupleCheck.issue_eq, on] using main
  · rw [ite_eq_right on]
    apply slots_spec
    · simp [Full.TupleCheck.issue_eq, root, on]
    · simp [Full.TupleCheck.optional_eq, on]

end seedbed_typescript.check.tuple
