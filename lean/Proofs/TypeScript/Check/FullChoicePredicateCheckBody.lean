import Proofs.TypeScript.Check.FullPredicateState
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.predicate_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
    {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem valid_owner_eq (t : Tag) : valid_owner t = ok (Full.predicateOwner t.view) := by
  cases t <;> rfl

private theorem predicate_eq (t : Tag) : predicate t = ok (t.view == .typePredicate) := by
  cases t <;> rfl

private theorem subject_spec {o : Handle} {owner : Full.Node}
    (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (atOwner : At (specSource src) x o owner) :
    subject src x h o ⦃ r => Found r (Full.Predicate.subject (specSource src) owner n) ⦄ := by
  rw [subject, Full.Predicate.subject]
  apply WP.spec_bind (roles.read_spec (key := 71#usize) (role := "parameterName") all incoming rfl)
  intro got found
  generalize n.atRole "parameterName" = answer at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some info v hdr =>
    apply WP.spec_bind (reserved_type_name.decoded_spec hdr src)
    intro decoded valid
    simp only [Option.bind_eq_bind, Option.bind_some]
    generalize v.decodedName (specSource src) = word at valid ⊢
    cases valid with
    | none => exact (WP.spec_ok _).mpr .none
    | some read =>
      apply WP.spec_bind (resolve_spec all read atOwner v.span)
      intro state eq
      rw [Option.bind_some, ← eq, ← hdr.span]
      exact stop_spec info.span state

theorem check_predicate_check_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src) :
    check_predicate_check src x h info s ⦃ r => Found r
      (Full.ChoicePredicateCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.predicateIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_predicate_check, Full.Predicate.classifier, bytes]
  simp only [predicate_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .typePredicate with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    apply WP.spec_bind (type_path.head_spec path)
    intro got found
    generalize (Full.CheckCursor.path fs).head? = answer at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr .none
    | @some frame owner role atOwner hr =>
      apply WP.spec_bind (all.header atOwner)
      rintro _ ⟨outer, rfl, parent⟩
      have named := type_path.role_eq hr 6#usize "type" rfl
      simp only [Option.bind_some, Full.Predicate.atParent, ↓reduceIte]
      by_cases good : frame.role = 6#usize
      · simp only [good, named.mp good, bne, beq_self_eq_true,
          Bool.not_true, Bool.false_or, valid_owner_eq, parent.tag, Std.bind_ok]
        cases Full.predicateOwner owner.kind
        · exact method_check.report_spec (marks.emit_placement_spec info.span _ hdr.span)
        · exact subject_spec all incoming atOwner
      · have bad := mt named.mpr good
        simp only [bne, beq_eq_false_iff_ne.mpr good, beq_eq_false_iff_ne.mpr bad, Bool.not_false,
          Bool.true_or, ↓reduceIte]
        exact method_check.report_spec (marks.emit_placement_spec info.span _ hdr.span)

theorem check_predicate_check_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_predicate_check src x h info s ⦃ r => Found r
      (Full.ChoicePredicateCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_predicate_check_ready (complete_file valid) incoming hdr path f.env rfl

end seedbed_typescript.check.predicate_check
