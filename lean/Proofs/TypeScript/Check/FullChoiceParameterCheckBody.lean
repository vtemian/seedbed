import Proofs.TypeScript.Check.FullParameterList
import Proofs.TypeScript.Check.FullBindingOwner
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.parameter_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open signatures

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem binding_spec (all : Complete src x) (incoming : At src x h n)
    (path : (projection src x).Path s fs) :
    binding x h s ⦃ r => Found r (Full.Signatures.binding n (Full.CheckCursor.path fs)) ⦄ := by
  rw [binding, Full.Signatures.binding]
  apply WP.spec_bind (has_spec (key := 7#usize) (role := "initializer") all incoming rfl)
  rintro _ rfl
  cases n.hasRole "initializer" with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    apply WP.spec_bind (has_spec (key := 46#usize) (role := "propertyName") all incoming rfl)
    rintro _ rfl
    cases n.hasRole "propertyName" with
    | true => exact (WP.spec_ok _).mpr .none
    | false =>
      apply WP.spec_bind (binding_owner_spec all path)
      intro result rel
      generalize Full.bindingOwner (Full.CheckCursor.path fs) = answer at rel ⊢
      cases rel with
      | none => exact (WP.spec_ok _).mpr .none
      | @some owner v present =>
        apply WP.spec_bind (all.header present)
        rintro _ ⟨info, rfl, hdr⟩
        change _ ⦃ r => Found r (do
          guard (v.kind.signature && !(v.hasRole "body"))
          return (⟨"bodyless_default", by decide⟩, (← n.atRole "name").span)) ⦄
        simp only [signature_eq, hdr.tag, Std.bind_ok]
        cases v.kind.signature with
        | false => exact (WP.spec_ok _).mpr .none
        | true =>
          apply WP.spec_bind (has_spec (key := 21#usize) (role := "body") all present rfl)
          rintro _ rfl
          cases v.hasRole "body" with
          | true => exact (WP.spec_ok _).mpr .none
          | false =>
            apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all incoming rfl)
            intro named rel
            generalize n.atRole "name" = key at rel ⊢
            cases rel with
            | none => exact (WP.spec_ok _).mpr .none
            | some hdr =>
              apply WP.spec_bind (marks.emit_bodyless_default_spec _ _ hdr.span)
              intro _ rel
              exact (WP.spec_ok _).mpr rel

private theorem under_spec (all : Complete src x) (incoming : At src x h n)
    (path : (projection src x).Path s fs) (span : text.Span) (he : specSpan span = n.span) :
    under x h span s ⦃ r => Found r (Full.Signatures.parameter n (Full.CheckCursor.path fs)) ⦄ := by
  rw [under, Full.Signatures.parameter]
  apply WP.spec_bind (owner_spec path)
  intro got rel
  generalize (Full.CheckCursor.path fs).head? = owner at rel ⊢
  cases owner with
  | none =>
    cases rel
    exact (WP.spec_ok _).mpr .none
  | some a =>
    cases rel with
    | some present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      simp only [signature_eq, hdr.tag, Std.bind_ok, Option.bind_eq_bind, Option.bind_some]
      cases a.parent.kind.signature with
      | false => exact (WP.spec_ok _).mpr .none
      | true =>
        apply WP.spec_bind (has_spec (key := 21#usize) (role := "body") all present rfl)
        rintro _ rfl
        apply WP.spec_bind (has_spec (key := 7#usize) (role := "initializer") all incoming rfl)
        rintro _ rfl
        cases n.hasRole "initializer" with
        | true =>
          cases a.parent.hasRole "body"
          · apply WP.spec_bind (marks.emit_bodyless_default_spec _ _ he)
            intro _ rel
            exact (WP.spec_ok _).mpr rel
          · exact (WP.spec_ok _).mpr .none
        | false =>
          cases a.parent.hasRole "body" with
          | false => exact (WP.spec_ok _).mpr .none
          | true =>
            apply WP.spec_bind (has_spec (key := 5#usize) (role := "questionToken") all incoming rfl)
            rintro _ rfl
            cases n.hasRole "questionToken" with
            | false => exact (WP.spec_ok _).mpr .none
            | true =>
              apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all incoming rfl)
              intro opt seen
              generalize n.atRole "name" = key at seen ⊢
              cases seen with
              | none => exact (WP.spec_ok _).mpr .none
              | @some k v vk =>
                simp only [pattern_eq, vk.tag, Std.bind_ok, Option.bind_some]
                cases v.kind.bindingPattern
                · exact (WP.spec_ok _).mpr .none
                · apply WP.spec_bind (marks.emit_binding_optional_spec _ _ he)
                  intro _ rel
                  exact (WP.spec_ok _).mpr rel

theorem check_parameter_check_ready {src : Slice U8} {file : SourceFile}
    (all : Complete (specSource src) file) {h : Handle} {n : Full.Node}
    (incoming : At (specSource src) file h n)
    {info : Header} (hdr : HeaderRel info n) {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) file).Path s fs)
    (env : Full.CheckEnv) :
    check_parameter_check src file h info s ⦃ r => Found r
      (Full.ChoiceParameterCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.parameterIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_parameter_check, Full.Signatures.dispatch]
  apply WP.spec_bind (parameters_spec info.tag)
  intro slot pos
  rw [hdr.tag] at pos
  rw [← pos]
  cases slot with
  | none =>
    simp only [element_eq, parameter_eq, hdr.tag, Std.bind_ok, Option.map_none, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
    cases n.kind == .bindingElement with
    | true => exact binding_spec all incoming path
    | false =>
      cases n.kind == .parameter
      · exact (WP.spec_ok _).mpr .none
      · exact under_spec all incoming path info.span hdr.span
  | some k =>
    have atSlot := Full.Signatures.slot_layout (i := k.val) pos.symm
    apply WP.spec_bind (many_spec (k := k) all incoming atSlot)
    rintro _ ⟨m, xs, rfl, hit, seq, span, count, trailing⟩
    rw [hit]
    exact scan_spec all incoming atSlot seq ⟨span, count.trans (congrArg List.length seq), trailing⟩

theorem check_parameter_check_using {src : Slice U8} {file : SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : file.Valid (specSource src) kind f) {h : Handle} {n : Full.Node}
    (incoming : At (specSource src) file h n)
    {info : Header} (hdr : HeaderRel info n) {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) file).Path s fs) :
    check_parameter_check src file h info s ⦃ r => Found r
      (Full.ChoiceParameterCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_parameter_check_ready (complete_file valid) incoming hdr path f.env

end seedbed_typescript.check.parameter_check
