import Proofs.TypeScript.Check.FullAccessorArity
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.accessor_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open signatures

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem accessor_eq (t : Tag) : accessor t = ok t.view.accessor := by
  cases t <;> rfl

private theorem getter_eq (t : Tag) : getter t = ok (t.view == .getAccessor) := by
  cases t <;> rfl

theorem class_like_eq (t : Tag) : class_like t = ok t.view.classLike := by
  cases t <;> rfl

private theorem concrete_eq (t : Tag) :
    concrete t = ok (t.view != .interfaceDeclaration && t.view != .typeLiteral) := by
  unfold concrete
  cases t <;> dsimp only <;> rw [Std.bind_ok] <;> rfl

private theorem shape_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (on : n.kind.accessor = true)
    (info : Header) (hdr : HeaderRel info n) (owner : Tag) (key : Full.Node) (span : text.Span)
    (keyEq : specSpan span = key.span) :
    shape src x info ⟨h, owner, span⟩ ⦃ r => Found r
      (Full.Signatures.shape (specSource src) n key owner.view) ⦄ := by
  rw [shape, Full.Signatures.shape]
  apply WP.spec_bind (abstract_member_spec all incoming on)
  rintro _ rfl
  apply WP.spec_bind (has_spec (key := 21#usize) (role := "body") all incoming rfl)
  rintro _ rfl
  have rest :
      (do
        let params ← items x h 2#usize
        let marked := core.option.Option.is_some params
        if marked then
          let issue ← marks.emit_type_parameters span
          ok (some issue)
        else
          let get ← getter info.tag
          arity src x h span get)
        ⦃ r => Found r
          (if (n.itemsAt "typeParameters").isSome then
            some (⟨"type_parameters", by decide⟩, key.span)
          else Full.Signatures.originalArity (specSource src) n key (n.childrenAt "parameters")) ⦄ := by
    apply WP.spec_bind (group_spec (k := 2#usize) (role := "typeParameters")
      all incoming (layout on).2.1)
    intro got rel
    generalize n.itemsAt "typeParameters" = typed at rel ⊢
    cases rel with
    | some => exact report_spec (marks.emit_type_parameters_spec _ _ keyEq)
    | none =>
      simp only [getter_eq, hdr.tag, Std.bind_ok, Full.Signatures.arity_eq _ _ _ _ on]
      exact arity_spec all incoming on key span keyEq (n.kind == .getAccessor)
  have miss :
      (do
        let r ← last_scalar src info.span.stop
        match r with
        | none => ok none
        | some s =>
          let issue ← marks.emit_missing_body s
          ok (some issue))
        ⦃ r => Found r (do
          let s ← n.finalCharacter (specSource src)
          return (⟨"missing_body", by decide⟩, s)) ⦄ := by
    apply WP.spec_bind (last_scalar_spec src info.span.stop)
    intro opt eq
    have stop : info.span.stop.val = n.span.stop := congrArg Span.stop hdr.span
    rw [stop] at eq
    rw [Full.Signatures.final_eq, ← eq]
    cases opt
    · exact (WP.spec_ok _).mpr .none
    · exact report_spec (marks.emit_missing_body_spec _ _ rfl)
  simp only [Full.Signatures.missing, concrete_eq, ambient_eq hdr, Std.bind_ok, Bool.and_assoc]
  cases n.flags.ambient <;> cases n.hasModifier .abstractKeyword <;> cases n.hasRole "body" <;>
    cases (owner.view != .interfaceDeclaration && owner.view != .typeLiteral) <;>
    first | exact miss | exact rest | exact report_spec (marks.emit_abstract_body_spec _ _ keyEq)

private theorem inspect_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (on : n.kind.accessor = true)
    (info : Header) (hdr : HeaderRel info n) (owner : Tag) :
    inspect src x h info owner ⦃ r => Found r
      (Full.Signatures.member (specSource src) n owner.view) ⦄ := by
  rw [inspect, Full.Signatures.member]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all incoming rfl)
  intro k rel
  generalize n.atRole "name" = key at rel ⊢
  cases rel with
  | none => exact (WP.spec_ok _).mpr .none
  | @some read key present =>
    simp only [class_like_eq, identifier_eq src present .Constructor "constructor" rfl,
      Std.bind_ok, Option.bind_eq_bind, Option.bind_some]
    have next := shape_spec all incoming on info hdr owner key read.span present.span
    cases owner.view.classLike <;> cases key.identifierIs (specSource src) "constructor" <;>
      first | exact next | exact report_spec (marks.emit_constructor_name_spec _ _ present.span)

theorem check_accessor_check_ready {src : Slice U8} {file : SourceFile}
    (all : Complete (specSource src) file) {h : Handle} {n : Full.Node}
    (incoming : At (specSource src) file h n)
    {info : Header} (hdr : HeaderRel info n) {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) file).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src) :
    check_accessor_check src file h info s ⦃ r => Found r
      (Full.ChoiceAccessorCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.accessorIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_accessor_check, Full.Signatures.accessor_eq, bytes]
  simp only [accessor_eq, hdr.tag, Std.bind_ok]
  cases on : n.kind.accessor with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    apply WP.spec_bind (owner_spec path)
    intro p rel
    generalize (Full.CheckCursor.path fs).head? = a at rel ⊢
    cases a with
    | none =>
      cases rel
      exact (WP.spec_ok _).mpr .none
    | some ancestor =>
      cases rel with
      | some present =>
        apply WP.spec_bind (all.header present)
        rintro _ ⟨owner, rfl, ownerHdr⟩
        have result := inspect_spec all incoming on info hdr owner.tag
        rw [ownerHdr.tag] at result
        exact result

theorem check_accessor_check_using {src : Slice U8} {file : SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : file.Valid (specSource src) kind f) {h : Handle} {n : Full.Node}
    (incoming : At (specSource src) file h n)
    {info : Header} (hdr : HeaderRel info n) {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) file).Path s fs) :
    check_accessor_check src file h info s ⦃ r => Found r
      (Full.ChoiceAccessorCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_accessor_check_ready (complete_file valid) incoming hdr path f.env rfl

end seedbed_typescript.check.accessor_check
