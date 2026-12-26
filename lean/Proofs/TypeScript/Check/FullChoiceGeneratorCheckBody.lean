import Proofs.TypeScript.Check.FullChoiceMethodCheckBody
import Proofs.TypeScript.Check.FullChoiceGeneratorCheckMarks
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.generator_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open signatures

abbrev Found := Reports Full.ChoiceGeneratorCheck.group

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem eligible_eq (tag : Tag) : eligible tag = ok (Full.Methods.eligible tag.view) := by
  cases tag <;> rfl

private theorem reported_object_spec {bytes : Source} (all : Complete bytes x)
    (path : (projection bytes x).Path s fs) (method : Option Issue) (n : Full.Node) :
    reported_object x s method ⦃ r => r =
      (method.isSome && Full.Methods.inObject ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  rw [reported_object]
  cases method with
  | none => exact (WP.spec_ok _).mpr rfl
  | some issue =>
    apply WP.spec_bind (owner_spec path)
    intro got rel
    unfold Full.Methods.inObject Full.Methods.owner
    generalize (Full.CheckCursor.path fs).head?.map Full.Ancestor.parent = owner at rel ⊢
    cases rel with
    | none => exact (WP.spec_ok _).mpr rfl
    | some present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      simp only [method_check.object_tag_eq, hdr.tag]
      exact (WP.spec_ok _).mpr rfl

private theorem star_issue_spec {bytes : Source} (all : Complete bytes x)
    (incoming : At bytes x h n) (star : text.Span) :
    star_issue x h n.flags.ambient star ⦃ r => Found r
      (Full.Methods.starIssue n (specSpan star)) ⦄ := by
  rw [star_issue, Full.Methods.starIssue]
  cases n.flags.ambient with
  | true => exact method_check.report_spec (marks.emit_ambient_spec star _ rfl)
  | false =>
    apply WP.spec_bind (has_spec (key := 21#usize) (role := "body") all incoming rfl)
    rintro _ rfl
    cases n.hasRole "body" with
    | true => exact (WP.spec_ok _).mpr .none
    | false => exact method_check.report_spec (marks.emit_missing_body_spec star _ rfl)

private theorem method_present {method : Option Issue} {issue : Full.Methods.Method}
    (result : method_check.Found method issue) : method.isSome = issue.isSome := by
  cases result <;> rfl

theorem check_generator_check_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) {method : Option Issue} (result : method_check.Found method
      (Full.ChoiceMethodCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩)) :
    check_generator_check x h info s method ⦃ r => Found r
      (Full.ChoiceGeneratorCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.generatorIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  have reported : method.isSome =
      (Full.methodIssue env ⟨n, Full.CheckCursor.path fs⟩).isSome := method_present result
  rw [check_generator_check, Full.Methods.generator_eq, ← reported]
  simp only [eligible_eq, hdr.tag, Std.bind_ok]
  cases Full.Methods.eligible n.kind with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    apply WP.spec_bind (roles.read_spec (key := 23#usize) (role := "asteriskToken")
      all incoming rfl)
    intro got rel
    generalize n.atRole "asteriskToken" = opt at rel ⊢
    cases rel with
    | none => exact (WP.spec_ok _).mpr .none
    | @some star v head =>
      apply WP.spec_bind (reported_object_spec all path method n)
      rintro _ rfl
      simp only [Option.bind_some, Full.Methods.afterStar, ambient_eq hdr, ← head.span]
      cases method.isSome && Full.Methods.inObject ⟨n, Full.CheckCursor.path fs⟩ with
      | true => exact (WP.spec_ok _).mpr .none
      | false => exact star_issue_spec all incoming star.span

theorem check_generator_check_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    (do
      let method ← method_check.check_method_check src x h info s
      check_generator_check x h info s method)
    ⦃ r => Found r (Full.ChoiceGeneratorCheck.group.classifier f.env
      ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  apply WP.spec_bind (method_check.check_method_check_using valid incoming hdr path)
  intro method previous
  exact check_generator_check_ready (complete_file valid) incoming hdr path f.env previous

end seedbed_typescript.check.generator_check
