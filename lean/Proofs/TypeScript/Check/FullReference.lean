import Spec.TypeScript.Full.CheckReferenceRun
import Proofs.TypeScript.Parser.FullRoleSearch
import Proofs.TypeScript.Check.FullOperand
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.reference

open Spec.TypeScript
open parser.full check_stack check_view source_file

def Status.fault : Status → Bool → Bool
  | .Invalid, opt => !opt
  | .Optional, opt => opt
  | .Writable, _ => false

private theorem wrapped_eq (t : Tag) : wrapped t = ok (Full.ReferenceCheck.wrapped t.view) := by
  cases t <;> rfl

private theorem access_eq (t : Tag) : access t = ok (Full.ReferenceCheck.access t.view) := by
  cases t <;> rfl

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

private theorem classify_spec {info : Header} (hdr : HeaderRel info n)
    (stop : Full.ReferenceCheck.wrapped n.kind = false) :
    classify info.tag info.flags.optional_chain ⦃ r => ∀ opt, r.fault opt = n.badReference opt ⦄ := by
  have flags : info.flags.optional_chain = n.flags.optionalChain :=
    congrArg Full.Flags.optionalChain hdr.flags
  simp only [classify, access_eq, Std.bind_ok, hdr.tag, flags, Full.ReferenceCheck.bad,
    Full.ReferenceCheck.stop n stop]
  cases Full.ReferenceCheck.access n.kind <;> cases n.flags.optionalChain <;>
    apply (WP.spec_ok _).mpr <;> intro opt <;> cases opt <;> rfl

theorem base_spec {h : Handle} {n : Full.Node} (all : Complete src x) (node : At src x h n) :
    base x h ⦃ r => ∀ opt, r.fault opt = n.badReference opt ⦄ := by
  rw [base, base_loop.eq_def]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [wrapped_eq, hdr.tag, Std.bind_ok]
  cases on : Full.ReferenceCheck.wrapped n.kind with
  | false => exact classify_spec hdr on
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression") all node rfl)
    intro inner rel
    obtain ⟨m, hm, eq, lt⟩ := Full.ReferenceCheck.descend n on
    rw [hm] at rel
    cases rel with
    | some child =>
      apply WP.spec_mono (base_spec all child)
      intro result good opt
      simp only [good, Full.ReferenceCheck.bad, eq]
termination_by sizeOf n
decreasing_by exact lt

structure Slots.Rel (hits : Slots) (invalid optional : Option Span) : Prop where
  first : hits.invalid.map specSpan = invalid
  second : hits.optional.map specSpan = optional

theorem empty_spec : empty ⦃ r => r.Rel none none ⦄ :=
  (WP.spec_ok _).mpr ⟨rfl, rfl⟩

theorem check_spec (src : Slice U8) (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    check src x h ⦃ r => r.Rel (Full.ReferenceCheck.check env false n)
      (Full.ReferenceCheck.check env true n) ⦄ := by
  rw [check]
  apply WP.spec_bind (base_spec all node)
  intro status result
  simp only [Full.ReferenceCheck.check, ← result]
  cases status with
  | Writable => exact empty_spec
  | Invalid =>
    apply WP.spec_bind (operand.span_spec src all node env bytes kind)
    intro range eq
    exact (WP.spec_ok _).mpr ⟨eq, rfl⟩
  | Optional =>
    apply WP.spec_bind (operand.span_spec src all node env bytes kind)
    intro range eq
    exact (WP.spec_ok _).mpr ⟨rfl, eq⟩

theorem iteration_eq (t : Tag) : iteration t = ok t.view.iterationBinding := by
  cases t <;> rfl

private theorem expression_eq (t : Tag) :
    expression t = ok (Full.LoopCheck.expression t.view) := by
  cases t <;> simp only [expression, Std.bind_ok] <;> rfl

theorem check_loop_target_using (src : Slice U8) (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    (path : List Full.Ancestor) :
    check_loop_target src x h ⦃ r => r.Rel
      (Full.LoopCheck.invalid.run env ⟨n, path⟩) (Full.LoopCheck.optional.run env ⟨n, path⟩) ⦄ := by
  rw [check_loop_target, Full.LoopCheck.invalid_run, Full.LoopCheck.optional_run]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [iteration_eq, hdr.tag, Std.bind_ok, Full.LoopCheck.target]
  cases n.kind.iterationBinding with
  | false => exact empty_spec
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (roles.first_spec (key := 7#usize) (role := "initializer") all node rfl)
    intro init rel
    generalize n.atRole "initializer" = answer at rel ⊢
    cases rel with
    | none => exact empty_spec
    | @some _ child present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨initial, rfl, valid⟩
      simp only [expression_eq, valid.tag, Std.bind_ok, Option.bind_some]
      cases Full.LoopCheck.expression child.kind with
      | false => exact empty_spec
      | true => exact check_spec src all present env bytes kind

end seedbed_typescript.check.reference
