import Proofs.TypeScript.Check.FullChoiceDynamicNameMarks
import Proofs.TypeScript.Check.FullChoiceTypeContextBody
import Proofs.TypeScript.Check.FullChoiceAccessorCheckBody
import Proofs.TypeScript.Check.FullNameChain
import Proofs.TypeScript.Check.FullSite
import Proofs.TypeScript.Parser.FullCheckFind
import Spec.TypeScript.Full.CheckSlotReads
import Spec.TypeScript.Full.CheckDynamicNameRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.dynamic_name

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open method_check (report_spec)

private abbrev Found := Reports Full.ChoiceDynamicName.group

private def Usage.view : Usage → Option Full.NameUse
  | .Member => some .enumMember
  | .Property => some .property
  | .Method => some .method
  | .Other => none

private def use (k : Full.Kind) : Usage :=
  match k.nameUse with
  | some .enumMember => .Member
  | some .property => .Property
  | some .method => .Method
  | none => .Other

private theorem use_view (k : Full.Kind) : (use k).view = k.nameUse := by
  rw [use]
  rcases k.nameUse with _ | u
  · rfl
  · cases u <;> rfl

private theorem usage_eq (t : Tag) : usage t = ok (use t.view) := by
  cases t <;> simp only [usage, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem computed_eq (t : Tag) : computed t = ok (t.view == .computedPropertyName) := by
  cases t <;> rfl

private theorem literal_eq (t : Tag) : literal t = ok t.view.literalKey := by
  cases t <;> rfl

private theorem prefix_eq (t : Tag) : «prefix» t = ok (t.view == .prefixUnaryExpression) := by
  cases t <;> rfl

private theorem number_eq (t : Tag) : number t = ok (t.view == .numericLiteral) := by
  cases t <;> rfl

private theorem interface_eq (t : Tag) : interface t = ok (t.view == .interfaceDeclaration) := by
  cases t <;> rfl

private theorem type_literal_eq (t : Tag) : type_literal t = ok (t.view == .typeLiteral) := by
  cases t <;> rfl

private def signs (k : Option TokenKind) : Bool := k == some .plus || k == some .minus

private theorem sign_eq (k : Option token.TokenKind) :
    sign k = ok (signs (k.map specTokenKind)) := by
  cases k with
  | none => rfl
  | some k => cases k <;> rfl

private theorem signed_eq (n : Full.Node) : n.signedNumber =
    (n.kind == .prefixUnaryExpression && (signs (n.slotToken 0) &&
      (n.atRole "operand").any (·.kind == .numericLiteral))) := by
  obtain ⟨s, k, fs, flags⟩ := n
  cases k <;> try rfl
  cases fs with
  | token t _ rest =>
    cases rest with
    | child key final => cases final; cases t <;> rfl

variable {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

theorem word_spec {src : Source} (all : Complete src x) (node : At src x h n) :
    site.token x h ⦃ r => r.map specTokenKind = n.slotToken 0 ⦄ := by
  rw [site.token]
  apply WP.spec_bind (word_of all node 0#usize)
  intro got eq
  cases got with
  | none => exact (WP.spec_ok _).mpr eq
  | some entry =>
    obtain ⟨role, value⟩ := entry
    cases value <;> exact (WP.spec_ok _).mpr eq

theorem signed_spec {src : Source} (all : Complete src x) (node : At src x h n)
    {t : Tag} (tag : t.view = n.kind) :
    signed x h t ⦃ r => r = n.signedNumber ⦄ := by
  rw [signed, signed_eq]
  simp only [prefix_eq, tag, Std.bind_ok]
  cases n.kind == .prefixUnaryExpression with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (word_spec all node)
    intro got eq
    simp only [sign_eq, eq, Std.bind_ok]
    cases signs (n.slotToken 0) with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      apply WP.spec_bind (roles.read_spec (key := 107#usize) (role := "operand") all node rfl)
      intro got found
      generalize n.atRole "operand" = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr rfl
      | some good =>
        simp only [number_eq, good.tag]
        exact (WP.spec_ok _).mpr rfl

private theorem nameable_spec {src : Source} (all : Complete src x) (node : At src x h n)
    {t : Tag} (tag : t.view = n.kind) :
    nameable x h t ⦃ r => r = n.nameable ⦄ := by
  rw [nameable, Full.Node.nameable]
  simp only [literal_eq, tag, Std.bind_ok]
  cases n.kind.literalKey with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    apply WP.spec_bind (signed_spec all node tag)
    rintro _ rfl
    cases n.signedNumber with
    | true => exact (WP.spec_ok _).mpr rfl
    | false => exact name_chain.valid_spec all node .Entity

private inductive KeyRel (src : Source) (x : SourceFile) :
    Option Key → Option (Full.Node × Full.Node) → Prop
  | none : KeyRel src x none none
  | some {k : Key} {key expr : Full.Node} (left : At src x k.node key)
      (right : At src x k.expr expr) (tag : k.tag.view = expr.kind)
      (span : specSpan k.span = key.span) : KeyRel src x (some k) (some (key, expr))

private theorem key_spec {src : Source} (all : Complete src x) (node : At src x h n) :
    key x h ⦃ r => KeyRel src x r (Full.DynamicName.keyed n) ⦄ := by
  rw [key, Full.DynamicName.keyed]
  apply WP.spec_bind (roles.first_spec (key := 4#usize) (role := "name") all node rfl)
  intro got found
  generalize n.atRole "name" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some k v present =>
    rw [Option.bind_some]
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [computed_eq, hdr.tag, Std.bind_ok]
    cases v.kind == .computedPropertyName with
    | false => exact (WP.spec_ok _).mpr .none
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression")
        all present rfl)
      intro got found
      generalize v.atRole "expression" = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr .none
      | some inner =>
        apply WP.spec_bind (all.header inner)
        rintro _ ⟨last, rfl, good⟩
        exact (WP.spec_ok _).mpr (.some present inner good.tag hdr.span)

private inductive TagRel : Option Tag → Option Full.Kind → Prop
  | none : TagRel none none
  | some (t : Tag) : TagRel (some t) (some t.view)

private theorem outside_spec {src : Source} (all : Complete src x)
    (path : (projection src x).Path s fs) :
    outside x s ⦃ r => TagRel r
      ((Full.CheckCursor.path fs).head?.map (·.parent.kind)) ⦄ := by
  rw [outside]
  apply WP.spec_bind (signatures.parent_spec path 0#usize)
  intro got found
  rw [show (0#usize).val = 0 from rfl, List.drop_zero] at found
  have same : (Full.CheckCursor.path fs).head?.map (·.parent.kind) =
      ((Full.CheckCursor.path fs).head?.map Full.Ancestor.parent).map Full.Node.kind := by
    rw [Option.map_map]
    rfl
  rw [same]
  generalize (Full.CheckCursor.path fs).head?.map Full.Ancestor.parent = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | some present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    rw [Option.map_some, ← hdr.tag]
    exact (WP.spec_ok _).mpr (.some info.tag)

private theorem property_spec (owner : Tag) (n : Full.Node) (span : text.Span) {m : Span}
    (eq : specSpan span = m) :
    property owner span ⦃ r => Found r (Full.DynamicName.labelled n .property owner.view m) ⦄ := by
  rw [property, Full.DynamicName.labelled, Full.memberLabel]
  simp only [interface_eq, type_literal_eq, accessor_check.class_like_eq, Std.bind_ok]
  cases owner.view == .interfaceDeclaration with
  | true => exact report_spec (marks.emit_interface_member_spec _ _ eq)
  | false =>
    cases owner.view == .typeLiteral with
    | true => exact report_spec (marks.emit_type_member_spec _ _ eq)
    | false =>
      cases owner.view.classLike with
      | true => exact report_spec (marks.emit_class_field_spec _ _ eq)
      | false => exact (WP.spec_ok _).mpr .none

private theorem method_spec {src : Source} (all : Complete src x) (node : At src x h n)
    (owner : Tag) (span : text.Span) {m : Span} (eq : specSpan span = m) :
    method x h n.flags.ambient owner span ⦃ r =>
      Found r (Full.DynamicName.labelled n .method owner.view m) ⦄ := by
  rw [method, Full.DynamicName.labelled, Full.memberLabel]
  simp only [interface_eq, type_literal_eq, accessor_check.class_like_eq, Std.bind_ok]
  cases owner.view == .interfaceDeclaration with
  | true => exact report_spec (marks.emit_interface_member_spec _ _ eq)
  | false =>
    cases owner.view == .typeLiteral with
    | true => exact report_spec (marks.emit_type_member_spec _ _ eq)
    | false =>
      cases owner.view.classLike with
      | false => exact (WP.spec_ok _).mpr .none
      | true =>
        cases n.flags.ambient with
        | true => exact report_spec (marks.emit_ambient_method_spec _ _ eq)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_bind (signatures.has_spec (key := 21#usize) (role := "body")
            all node rfl)
          rintro _ rfl
          cases n.hasRole "body" with
          | true => exact (WP.spec_ok _).mpr .none
          | false => exact report_spec (marks.emit_overload_spec _ _ eq)

private theorem owner_eq (t : Tag) : owner t = ok t.view.nameUse.isSome := by
  rw [owner, usage_eq, ← use_view, Std.bind_ok]
  cases use t.view <;> simp only [Std.bind_ok] <;> rfl

private theorem named_spec {src : Source} (all : Complete src x) (node : At src x h n)
    (path : (projection src x).Path s fs) {info : Header} (hdr : HeaderRel info n) :
    named x h info s ⦃ r => Found r (n.kind.nameUse.bind fun use =>
      (Full.DynamicName.keyed n).bind fun p =>
        Full.DynamicName.chosen n ((Full.CheckCursor.path fs).head?.map (·.parent.kind)) p.1 p.2 use) ⦄ := by
  rw [named]
  apply WP.spec_bind (key_spec all node)
  intro got rel
  generalize Full.DynamicName.keyed n = answer at rel ⊢
  cases rel with
  | none =>
    cases n.kind.nameUse <;> exact (WP.spec_ok _).mpr .none
  | @some k key expr left right tag span =>
    simp only [usage_eq, hdr.tag, Std.bind_ok, ← use_view]
    cases use n.kind with
    | Other => exact (WP.spec_ok _).mpr .none
    | Member =>
      simp only [Usage.view, Option.bind_some, Full.DynamicName.chosen, enum_name, literal_eq, tag, Std.bind_ok]
      cases expr.kind.literalKey with
      | true => exact (WP.spec_ok _).mpr .none
      | false => exact report_spec (marks.emit_enum_member_spec _ _ span)
    | Property =>
      simp only [Usage.view, Option.bind_some, Full.DynamicName.chosen, property_name]
      apply WP.spec_bind (nameable_spec all right tag)
      rintro _ rfl
      cases expr.nameable with
      | true => exact (WP.spec_ok _).mpr .none
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (type_context.mapped_name_spec all left)
        rintro _ rfl
        cases key.mappedPropertyName with
        | true => exact (WP.spec_ok _).mpr .none
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply WP.spec_bind (outside_spec all path)
          intro got rel
          generalize (Full.CheckCursor.path fs).head?.map (·.parent.kind) = outer at rel ⊢
          cases rel with
          | none => exact (WP.spec_ok _).mpr .none
          | some t => exact property_spec t n k.span span
    | Method =>
      simp only [Usage.view, Option.bind_some, Full.DynamicName.chosen, method_name, signatures.ambient_eq hdr]
      apply WP.spec_bind (nameable_spec all right tag)
      rintro _ rfl
      cases expr.nameable with
      | true => exact (WP.spec_ok _).mpr .none
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (outside_spec all path)
        intro got rel
        generalize (Full.CheckCursor.path fs).head?.map (·.parent.kind) = outer at rel ⊢
        cases rel with
        | none => exact (WP.spec_ok _).mpr .none
        | some t => exact method_spec all node t k.span span

theorem check_dynamic_name_ready {src : Slice U8} (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) :
    check_dynamic_name src x h info s ⦃ r => Found r
      (Full.ChoiceDynamicName.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.dynamicNameIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_dynamic_name, Full.DynamicName.issue_eq]
  simp only [owner_eq, hdr.tag, Std.bind_ok]
  have rest := named_spec all incoming path hdr
  generalize n.kind.nameUse = use at rest ⊢
  cases use with
  | none => exact (WP.spec_ok _).mpr .none
  | some => exact rest

theorem check_dynamic_name_using {src : Slice U8} {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_dynamic_name src x h info s ⦃ r => Found r
      (Full.ChoiceDynamicName.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_dynamic_name_ready (complete_file valid) incoming hdr path f.env

end seedbed_typescript.check.dynamic_name
