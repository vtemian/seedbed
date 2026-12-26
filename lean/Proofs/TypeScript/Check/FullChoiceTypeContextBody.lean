import Proofs.TypeScript.Check.FullTypeContextMember
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.type_context

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
    {env : Full.CheckEnv} {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem computed_eq (t : Tag) : computed t = ok (t.view == .computedPropertyName) := by
  cases t <;> rfl

private theorem in_eq (t : Tag) : in_keyword t = ok (t.view == .inKeyword) := by
  cases t <;> rfl

private theorem mapped_eq (t : Tag) : mapped t = ok (t.view == .mappedType) := by
  cases t <;> rfl

private theorem conditional_eq (t : Tag) : conditional t = ok (t.view == .conditionalType) := by
  cases t <;> rfl

theorem mapped_name_spec {bytes : Source} (all : Complete bytes x) (incoming : At bytes x h n) :
    mapped_name x h ⦃ r => r = n.mappedPropertyName ⦄ := by
  rw [mapped_name, Full.Node.mappedPropertyName]
  apply WP.spec_bind (all.header incoming)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [computed_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .computedPropertyName with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression")
      all incoming rfl)
    intro got found
    generalize n.atRole "expression" = expr at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | @some k v present =>
      apply WP.spec_bind (roles.read_spec (key := 101#usize) (role := "operatorToken")
        all present rfl)
      intro op rel
      simp only [Option.any_some]
      generalize v.atRole "operatorToken" = word at rel ⊢
      cases rel with
      | none => exact (WP.spec_ok _).mpr rfl
      | some shape =>
        simp only [in_eq, shape.tag]
        exact (WP.spec_ok _).mpr rfl

private theorem property_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (path : (projection (specSource src) x).Path s fs)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    property src x h s ⦃ r => Found r (Full.TypeContext.property env n
      ((Full.CheckCursor.path fs).head?.map Full.Ancestor.parent)) ⦄ := by
  rw [property, Full.TypeContext.property]
  apply WP.spec_bind (roles.first_spec (key := 4#usize) (role := "name") all incoming rfl)
  intro got found
  generalize n.atRole "name" = key at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some k v present =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    apply WP.spec_bind (mapped_name_spec all present)
    rintro _ rfl
    by_cases mapped : v.mappedPropertyName = true
    · simp only [mapped, ↓reduceIte]
      apply WP.spec_bind (signatures.parent_spec path 0#usize)
      intro outer p
      rw [show (0#usize).val = 0 from rfl, List.drop_zero] at p
      generalize (Full.CheckCursor.path fs).head?.map Full.Ancestor.parent = a at p ⊢
      cases p with
      | none => exact (WP.spec_ok _).mpr .none
      | @some parent owner atParent =>
        apply WP.spec_bind (all.header atParent)
        rintro _ ⟨info, rfl, hdr⟩
        simp only [mapped_eq, hdr.tag, Std.bind_ok, bne, Option.bind_some]
        by_cases ht : (owner.kind == .mappedType) = true
        · simp only [ht, Bool.not_true, ↓reduceIte]
          exact (WP.spec_ok _).mpr .none
        · simp only [ht, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          exact report_spec all atParent bytes kind false
    · simp only [mapped, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).mpr .none

private theorem permits_loop_spec {bytes : Source} (all : Complete bytes x)
    (path : (projection bytes x).Path s fs) (i : Usize) :
    permits_loop x s i ⦃ r => r =
      Full.TypeContext.permits ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [permits_loop]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside, Full.TypeContext.permits, List.any_cons]
    have atParent := path.ancestor i
    rw [List.getElem?_eq_getElem inside] at atParent
    apply WP.spec_bind atParent
    intro frame valid
    generalize (Full.CheckCursor.path fs)[i.val] = ancestor at valid ⊢
    obtain ⟨parent, role⟩ := ancestor
    cases valid with
    | @some f _ _ present hr =>
      have named := type_path.role_eq hr 79#usize "extendsType" rfl
      have continueHere :
          (do let j ← i + 1#usize; permits_loop x s j)
          ⦃ r => r = Full.TypeContext.permits
            ((Full.CheckCursor.path fs).drop (i.val + 1)) ⦄ := by
        step as ⟨j, hj⟩
        rw [← hj]
        exact permits_loop_spec all path j
      by_cases good : f.role = 79#usize
      · have key := named.mp good
        simp only [good, key, beq_self_eq_true, Bool.and_true, ↓reduceIte]
        apply WP.spec_bind (all.header present)
        rintro _ ⟨info, rfl, hdr⟩
        simp only [conditional_eq, hdr.tag, Std.bind_ok]
        cases parent.kind == .conditionalType with
        | true => exact (WP.spec_ok _).mpr rfl
        | false => exact continueHere
      · have bad : role ≠ "extendsType" := mt named.mpr good
        simp only [good, beq_eq_false_iff_ne.mpr bad, Bool.and_false, Bool.false_or,
          ↓reduceIte]
        exact continueHere
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    exact (WP.spec_ok _).mpr rfl
termination_by (Full.CheckCursor.path fs).length - i.val
decreasing_by scalar_decr_tac

theorem check_type_context_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_type_context src x h info s ⦃ r => Found r
      (Full.ChoiceTypeContext.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.typeContextIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_type_context, Full.TypeContext.classifier, Full.TypeContext.classify]
  apply WP.spec_bind (target_spec info.tag)
  intro action eq
  rw [hdr.tag] at eq
  rw [← eq]
  cases action with
  | Other => exact (WP.spec_ok _).mpr .none
  | Mapped => exact report_spec all incoming bytes kind true
  | Property => exact property_spec all incoming path bytes kind
  | Infer =>
    have test : permits x s ⦃ r => r = Full.TypeContext.permits (Full.CheckCursor.path fs) ⦄ :=
      permits_loop_spec all path 0#usize
    apply WP.spec_bind test
    rintro _ rfl
    cases Full.TypeContext.permits (Full.CheckCursor.path fs)
    · exact method_check.report_spec (marks.emit_infer_spec info.span _ hdr.span)
    · exact (WP.spec_ok _).mpr .none

theorem check_type_context_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_type_context src x h info s ⦃ r => Found r
      (Full.ChoiceTypeContext.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_type_context_ready (complete_file valid) incoming hdr path f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind)

end seedbed_typescript.check.type_context
