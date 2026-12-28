import Proofs.TypeScript.Check.FullChoiceAccessorCheckBody
import Proofs.TypeScript.Check.FullChoiceFieldCheckMarks
import Proofs.TypeScript.Check.FullMethodObject
import Proofs.TypeScript.Check.FullModifiers
import Proofs.TypeScript.Check.FullOperand
import Proofs.TypeScript.Parser.FullKeyEqual
import Spec.TypeScript.Full.CheckFieldSteps
import Spec.TypeScript.Full.CheckKeyRoute
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.field_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open method_check (report_spec)

private abbrev Found := Reports Full.ChoiceFieldCheck.group

private theorem declared_eq (t : Tag) : declared t = ok (t.view == .propertyDeclaration) := by
  cases t <;> rfl

private theorem signature_eq (t : Tag) : signature t = ok (t.view == .propertySignature) := by
  cases t <;> rfl

private theorem computed_eq (t : Tag) : computed t = ok (t.view == .computedPropertyName) := by
  cases t <;> rfl

private theorem membership_eq (t : Tag) : membership t = ok (t.view == .inKeyword) := by
  cases t <;> rfl

private theorem text_eq (t : Tag) : text t = ok (t.view == .stringLiteral) := by
  cases t <;> rfl

private theorem interface_eq (t : Tag) : interface t = ok (t.view == .interfaceDeclaration) := by
  cases t <;> rfl

private theorem literal_eq (t : Tag) : literal t = ok (t.view == .typeLiteral) := by
  cases t <;> rfl

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem mapped_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (t : Tag) (tag : t.view = n.kind) :
    mapped x h t ⦃ r => r = n.mappedPropertyName ⦄ := by
  rw [mapped, computed_eq, tag, Std.bind_ok, Full.Node.mappedPropertyName]
  cases n.kind == .computedPropertyName with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression") all node rfl)
    intro got found
    generalize n.atRole "expression" = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | @some key expr present =>
      rw [Option.any_some]
      apply WP.spec_bind (roles.read_spec (key := 101#usize) (role := "operatorToken") all
        present rfl)
      intro got found
      generalize expr.atRole "operatorToken" = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr rfl
      | @some op word hdr =>
        dsimp only
        rw [membership_eq, hdr.tag, Option.any_some]
        exact (WP.spec_ok _).mpr rfl

private theorem initialized_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) (outer : Tag) :
    initialized src x h outer ⦃ r => Found r (Full.Fields.initialized env n outer.view) ⦄ := by
  rw [initialized, Full.Fields.initialized]
  apply WP.spec_bind (roles.first_spec (key := 7#usize) (role := "initializer") all node rfl)
  intro got found
  generalize n.atRole "initializer" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some key value present =>
    apply WP.spec_bind (operand.span_spec src all present env bytes kind)
    intro at_ eq
    rw [Option.bind_some, ← eq]
    cases at_ with
    | none => exact (WP.spec_ok _).mpr .none
    | some span =>
      simp only [interface_eq, literal_eq, Std.bind_ok, Option.map_some, Option.bind_some]
      cases outer.view == .interfaceDeclaration with
      | true => exact report_spec (marks.emit_interface_initializer_spec _ _ rfl)
      | false =>
        cases outer.view == .typeLiteral with
        | true => exact report_spec (marks.emit_type_initializer_spec _ _ rfl)
        | false => exact (WP.spec_ok _).mpr .none

private theorem constructor_spec {info : Header} {nm : Full.Node} (hdr : HeaderRel info nm) :
    constructor_name src info ⦃ r => r = Full.Fields.constructorName (specSource src) nm ⦄ := by
  rw [constructor_name, text_eq, hdr.tag, Std.bind_ok, Full.Fields.constructorName]
  by_cases on : nm.kind = .stringLiteral
  · have key := (Full.SourceKey.text_key (specSource src) (n := nm) (mode := .quoted)
      (by rw [on]; rfl)).2
    rw [beq_iff_eq.mpr on, key, ← hdr.span]
    let word := Array.to_slice (Array.make 11#usize [99#u8, 111#u8, 110#u8, 115#u8, 116#u8, 114#u8,
      117#u8, 99#u8, 116#u8, 111#u8, 114#u8])
    have text : specSource word = Initial.ascii "constructor" := by rfl
    rw [← text]
    simp only [↓reduceIte, lift, Std.bind_ok, Bool.true_and]
    exact check_keys.spells_spec src info.span .Quoted word
  · rw [beq_eq_false_iff_ne.mpr on]
    exact (WP.spec_ok _).mpr rfl

private theorem optional_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) :
    optional_accessor x h ⦃ r => r.map specSpan =
      if n.hasModifier .accessorKeyword then (n.atRole "questionToken").map Full.Node.span
      else none ⦄ := by
  rw [optional_accessor]
  apply WP.spec_bind (modifiers.collect_spec all node)
  intro seen eq
  have same : seen.accessor = n.hasModifier .accessorKeyword :=
    (congrArg Full.Modifiers.Seen.accessor eq).trans (modifiers.has_reverse _ _)
  rw [same]
  cases n.hasModifier .accessorKeyword with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (roles.read_spec (key := 5#usize) (role := "questionToken") all node rfl)
    intro got found
    generalize n.atRole "questionToken" = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | some hdr => exact (WP.spec_ok _).mpr (congrArg some hdr.span)

private theorem settled_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) :
    settled x h n.flags.ambient ⦃ r => r = Full.Fields.settled n ⦄ := by
  rw [settled, Full.Fields.settled]
  cases n.flags.ambient with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
    apply WP.spec_bind (modifiers.collect_spec all node)
    intro seen eq
    have fixed : core.option.Option.is_some seen.in_static = n.hasModifier .staticKeyword := by
      change seen.in_static.isSome = _
      have spot := congrArg Full.Modifiers.Seen.inStatic eq
      change seen.in_static.map specSpan = _ at spot
      rw [← Option.isSome_map (f := specSpan), spot]
      exact (Full.Modifiers.has_spot _ _).symm.trans (modifiers.has_reverse _ _)
    have same : seen.is_abstract = n.hasModifier .abstractKeyword :=
      (congrArg Full.Modifiers.Seen.isAbstract eq).trans (modifiers.has_reverse _ _)
    simp only [fixed, same]
    cases n.hasModifier .staticKeyword <;> exact (WP.spec_ok _).mpr rfl

private theorem definite_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n) (outer : Tag) :
    definite x h info outer ⦃ r => Found r (Full.Fields.definite n outer.view) ⦄ := by
  rw [definite, Full.Fields.definite]
  apply WP.spec_bind (roles.read_spec (key := 24#usize) (role := "exclamationToken") all node rfl)
  intro got found
  generalize n.atRole "exclamationToken" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some bang mark at_ =>
    rw [Option.bind_some]
    apply WP.spec_bind (roles.first_spec (key := 7#usize) (role := "initializer") all node rfl)
    intro got found
    rw [Full.Node.hasRole, Full.Node.hasRole]
    generalize n.atRole "initializer" = value at found ⊢
    cases found with
    | some present => exact report_spec (marks.emit_definite_initializer_spec _ _ at_.span)
    | none =>
      apply WP.spec_bind (roles.first_spec (key := 6#usize) (role := "type") all node rfl)
      intro got found
      generalize n.atRole "type" = value at found ⊢
      cases found with
      | none => exact report_spec (marks.emit_definite_type_spec _ _ at_.span)
      | some present =>
        simp only [Option.isSome_none, Option.isSome_some,
          Bool.false_eq_true, ↓reduceIte, accessor_check.class_like_eq, Std.bind_ok]
        cases outer.view.classLike with
        | false => exact report_spec (marks.emit_definite_context_spec _ _ at_.span)
        | true =>
          simp only [↓reduceIte, Bool.not_true, Bool.false_or]
          rw [signatures.ambient_eq hdr]
          apply WP.spec_bind (settled_spec all node)
          rintro _ rfl
          cases Full.Fields.settled n with
          | false => exact (WP.spec_ok _).mpr .none
          | true => exact report_spec (marks.emit_definite_context_spec _ _ at_.span)

private theorem member_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {title : Header} {nm : Full.Node}
    (hdr : HeaderRel title nm) (outer : Tag) :
    member src x h title outer ⦃ r =>
      Found r (Full.Fields.member (specSource src) n nm outer.view) ⦄ := by
  rw [member, Full.Fields.member, accessor_check.class_like_eq, Std.bind_ok]
  cases outer.view.classLike with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    apply WP.spec_bind (constructor_spec hdr)
    rintro _ rfl
    cases Full.Fields.constructorName (specSource src) nm with
    | true => exact report_spec (marks.emit_constructor_name_spec _ _ hdr.span)
    | false =>
      apply WP.spec_bind (optional_spec all node)
      intro got eq
      have same : (if n.hasModifier .accessorKeyword then
          (n.atRole "questionToken").map fun q =>
            ((⟨"optional_accessor", by decide⟩, q.span) : Alternative .field_check × Span)
          else none) = (got.map specSpan).map fun at_ => (⟨"optional_accessor", by decide⟩, at_) := by
        rw [eq]
        cases n.hasModifier .accessorKeyword <;> cases n.atRole "questionToken" <;> rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [same]
      cases got with
      | none => exact (WP.spec_ok _).mpr .none
      | some span => exact report_spec (marks.emit_optional_accessor_spec _ _ rfl)

private theorem body_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) {info : Header} (hdr : HeaderRel info n)
    (bySignature : Bool) :
    (do
      let o1 ← signatures.parent s 0#usize
      match o1 with
      | none => ok none
      | some owner =>
        let o2 ← header x owner
        match o2 with
        | none => ok none
        | some outer =>
          let o3 ← roles.first x h 4#usize
          match o3 with
          | none => ok none
          | some key =>
            let o4 ← header x key
            match o4 with
            | none => ok none
            | some title =>
              let b1 ← mapped x key title.tag
              if b1 then ok none
              else if bySignature then initialized src x h outer.tag
              else
                let o5 ← member src x h title outer.tag
                match o5 with
                | none => definite x h info outer.tag
                | some _ => ok o5) ⦃ r => Found r
      (((Full.CheckCursor.path fs).head?.map Full.Ancestor.parent).bind fun owner =>
        (n.atRole "name").bind fun nm =>
          if nm.mappedPropertyName then none
          else if bySignature then Full.Fields.initialized env n owner.kind
          else Full.Fields.declared env n nm owner.kind) ⦄ := by
  apply WP.spec_bind (signatures.owner_spec path)
  intro got found
  generalize (Full.CheckCursor.path fs).head?.map Full.Ancestor.parent = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some _ owner present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨outer, rfl, above⟩
    apply WP.spec_bind (roles.first_spec (key := 4#usize) (role := "name") all node rfl)
    intro got found
    generalize n.atRole "name" = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr .none
    | @some key nm child =>
      apply WP.spec_bind (all.header child)
      rintro _ ⟨title, rfl, label⟩
      apply WP.spec_bind (mapped_spec all child title.tag label.tag)
      rintro _ rfl
      rw [Option.bind_some, Option.bind_some, ← above.tag]
      cases nm.mappedPropertyName with
      | true => exact (WP.spec_ok _).mpr .none
      | false =>
        cases bySignature with
        | true => exact initialized_spec all node env bytes kind outer.tag
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Full.Fields.declared, bytes]
          apply WP.spec_bind (member_spec all node label outer.tag)
          intro first hit
          generalize Full.Fields.member (specSource src) n nm outer.tag.view = answer at hit ⊢
          cases hit with
          | none => exact definite_spec all node hdr outer.tag
          | hit member span => exact (WP.spec_ok _).mpr (.hit member span)

theorem check_field_check_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_field_check src x h info s ⦃ r => Found r
      (Full.ChoiceFieldCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.fieldProblem env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_field_check, Full.Fields.steps_eq, Full.Fields.steps, Full.Fields.field]
  simp only [declared_eq, signature_eq, hdr.tag, Std.bind_ok]
  by_cases on : n.kind = .propertyDeclaration
  · simp only [on]
    exact body_spec all incoming path env bytes kind hdr false
  · simp only [beq_eq_false_iff_ne.mpr on]
    cases n.kind == .propertySignature with
    | false => exact (WP.spec_ok _).mpr .none
    | true => exact body_spec all incoming path env bytes kind hdr true

theorem check_field_check_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs) :
    check_field_check src x h info s ⦃ r => Found r
      (Full.ChoiceFieldCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_field_check_ready (complete_file valid) incoming hdr path f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind)

theorem abstract_initializer_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n) :
    abstract_initializer x h info ⦃ r => r.map specSpan = Full.Fields.separate n ⦄ := by
  rw [abstract_initializer, Full.Fields.separate]
  simp only [declared_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .propertyDeclaration with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
    intro got found
    generalize n.atRole "name" = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | @some title nm label =>
      rw [Option.bind_some, Full.Node.hasRole]
      apply WP.spec_bind (roles.first_spec (key := 7#usize) (role := "initializer") all node rfl)
      intro got found
      generalize n.atRole "initializer" = value at found ⊢
      cases found with
      | none => exact (WP.spec_ok _).mpr rfl
      | some _ =>
        simp only [Option.isSome_some, ↓reduceIte]
        apply WP.spec_bind (modifiers.collect_spec all node)
        intro seen eq
        have same : seen.is_abstract = n.hasModifier .abstractKeyword :=
          (congrArg Full.Modifiers.Seen.isAbstract eq).trans (modifiers.has_reverse _ _)
        rw [same]
        cases n.hasModifier .abstractKeyword with
        | false => exact (WP.spec_ok _).mpr rfl
        | true => exact (WP.spec_ok _).mpr (congrArg some label.span)

theorem check_fields_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_fields src x h info s ⦃ r =>
      Found r.problem (Full.ChoiceFieldCheck.group.classifier env
        ⟨n, Full.CheckCursor.path fs⟩) ∧
      r.initializer.map specSpan =
        Full.abstractInitializer env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_fields, Full.Fields.separate_eq]
  apply WP.spec_bind (check_field_check_ready all incoming hdr path env bytes kind)
  intro first left
  apply WP.spec_bind (abstract_initializer_spec all incoming hdr)
  intro second right
  exact (WP.spec_ok _).mpr ⟨left, right⟩

end seedbed_typescript.check.field_check
