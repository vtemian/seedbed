import Proofs.TypeScript.Check.FullChoiceImportArgumentMarks
import Proofs.TypeScript.Check.FullMethodObject
import Proofs.TypeScript.Check.FullModuleReads
import Proofs.TypeScript.Check.FullOperand
import Proofs.TypeScript.Check.FullContainerOffset
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.import_argument

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open method_check (report_spec)

private abbrev Found := Reports Full.ChoiceImportArgument.group

private theorem keyword_eq (t : Tag) : keyword t = ok (t.view == .importKeyword) := by
  cases t <;> rfl

private theorem meta_eq (t : Tag) : «meta» t = ok (t.view == .metaProperty) := by
  cases t <;> rfl

private theorem import_type_eq (t : Tag) : import_type t = ok (t.view == .importType) := by
  cases t <;> rfl

private theorem call_eq (t : Tag) : call t = ok (t.view == .callExpression) := by
  cases t <;> rfl

private theorem literal_eq (t : Tag) : literal t = ok (t.view == .literalType) := by
  cases t <;> rfl

private theorem text_eq (t : Tag) : text t = ok (t.view == .stringLiteral) := by
  cases t <;> rfl

private theorem spread_eq (t : Tag) : spread t = ok (t.view == .spreadElement) := by
  cases t <;> rfl

private theorem scope_eq (t : Tag) : scope t = ok (Full.Modules.scope t.view) := by
  cases t <;> rfl

private theorem importing_eq (k : Option token.TokenKind) :
    importing k = ok (k.map specTokenKind == some .kwImport) := by
  cases k with
  | none => rfl
  | some word => cases word <;> rfl

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

theorem target_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) :
    target src x h ⦃ r => r =
      (n.atRole "expression").any (Full.importTarget (specSource src)) ⦄ := by
  rw [target]
  apply WP.spec_bind (roles.first_spec (key := 10#usize) (role := "expression") all node rfl)
  intro got found
  generalize n.atRole "expression" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some key callee present =>
    rw [Option.any_some, Full.import_target_eq]
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [keyword_eq, meta_eq, hdr.tag, Std.bind_ok]
    cases callee.kind == .importKeyword with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      cases callee.kind == .metaProperty with
      | false => exact (WP.spec_ok _).mpr rfl
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply WP.spec_bind (site.word_spec all present)
        intro word eq
        simp only [importing_eq, eq, Std.bind_ok]
        cases callee.slotToken 0 == some .kwImport with
        | false => exact (WP.spec_ok _).mpr rfl
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all present rfl)
          intro id got
          generalize callee.atRole "name" = value at got ⊢
          cases got with
          | none => exact (WP.spec_ok _).mpr rfl
          | some good =>
            simp only [signatures.identifier_eq src good .Defer "defer" rfl]
            exact (WP.spec_ok _).mpr rfl

private theorem quoted_spec {src : Source} (all : Complete src x) (node : At src x h n)
    {info : Header} (hdr : HeaderRel info n) :
    quoted x h info ⦃ r => r = Full.Modules.quoted n ⦄ := by
  rw [quoted, Full.Modules.quoted]
  simp only [literal_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .literalType with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    apply WP.spec_bind (roles.read_spec (key := 66#usize) (role := "literal") all node rfl)
    intro got found
    generalize n.atRole "literal" = value at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | some good =>
      simp only [text_eq, good.tag]
      exact (WP.spec_ok _).mpr rfl

private theorem type_argument_spec {src : Source} (all : Complete src x) (node : At src x h n) :
    type_argument x h ⦃ r => Found r (Full.Modules.typeArgument n) ⦄ := by
  rw [type_argument, Full.Modules.typeArgument]
  apply WP.spec_bind (roles.first_spec (key := 75#usize) (role := "argument") all node rfl)
  intro got found
  generalize n.atRole "argument" = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some key arg present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    apply WP.spec_bind (quoted_spec all present hdr)
    rintro _ rfl
    rw [Option.bind_some]
    cases Full.Modules.quoted arg with
    | true => exact (WP.spec_ok _).mpr .none
    | false => exact report_spec (marks.emit_type_spec _ _ hdr.span)

private def finder (x : SourceFile) (h : Handle) (slot : Usize) : Finder text.Span where
  run i := first_spread_loop i x h slot
  test _ info := spread info.tag
  out info := info.span

private theorem unroll (x : SourceFile) (h : Handle) (slot : Usize) :
    (finder x h slot).Unroll x h slot := by
  intro i
  simp only [finder]
  rw [first_spread_loop]
  rfl

private theorem count_spec {src : Source} (all : Complete src x) (node : At src x h n)
    (on : n.kind = .callExpression) {info : Header} (hdr : HeaderRel info n) :
    (do
      let o ← roles.locate x h 13#usize
      match o with
      | none => ok none
      | some slot =>
        let o1 ← items x h slot
        match o1 with
        | none => ok none
        | some list =>
          if list.count = 0#usize then do
            let i ← marks.emit_arity info.span
            ok (some i)
          else if list.count > 2#usize then do
            let i ← marks.emit_arity info.span
            ok (some i)
          else do
            let o2 ← first_spread x h slot
            match o2 with
            | none => ok none
            | some span =>
              let i ← marks.emit_spread span
              ok (some i)) ⦃ r => Found r
        (if (n.childrenAt "arguments").length = 0 ∨ 2 < (n.childrenAt "arguments").length then
          some (⟨"arity", by decide⟩, n.span)
        else ((n.childrenAt "arguments").find? (·.kind == .spreadElement)).map fun s =>
          (⟨"spread", by decide⟩, s.span)) ⦄ := by
  apply WP.spec_bind (roles.locate_spec (key := 13#usize) (role := "arguments") all node rfl)
  intro got found
  cases found with
  | none absent => rw [on] at absent; exact absurd (by decide) absent
  | @some slot pos =>
    apply WP.spec_bind (group_spec all node pos)
    intro list rel
    have search := Finder.spec (finder x h slot) all node pos (unroll x h slot)
      (·.kind == .spreadElement) (by
        intro k v info _ good
        simp only [finder, spread_eq, good.tag]
        exact (WP.spec_ok _).mpr rfl) 0#usize
    change _ ⦃ r => ∃ got, r = _ ∧ roles.Viewed got ((n.childrenAt "arguments").find? _) ⦄ at search
    obtain ⟨ns, eq, values⟩ := Full.CheckView.many_at (n := n) (k := 3) (role := "arguments")
      (by rw [on]; rfl)
    rw [eq] at rel
    cases rel with
    | @some xs _ span count trailing =>
      rw [← values] at count
      dsimp only
      split
      next zero =>
        rw [ite_eq_left (.inl (by scalar_tac))]
        exact report_spec (marks.emit_arity_spec _ _ hdr.span)
      next some_ =>
        split
        next more =>
          rw [ite_eq_left (.inr (by scalar_tac))]
          exact report_spec (marks.emit_arity_spec _ _ hdr.span)
        next few =>
          rw [ite_eq_right (by scalar_tac)]
          apply WP.spec_bind search
          rintro _ ⟨hit, rfl, seen⟩
          generalize (n.childrenAt "arguments").find? _ = answer at seen ⊢
          cases seen with
          | none => exact (WP.spec_ok _).mpr .none
          | some good => exact report_spec (marks.emit_spread_spec _ _ good.span)

private theorem arguments_spec {src : Source} (all : Complete src x) (node : At src x h n)
    (on : n.kind = .callExpression) {info : Header} (hdr : HeaderRel info n) :
    arguments x h info ⦃ r => Found r (Full.Modules.arguments n) ⦄ := by
  rw [arguments, Full.Modules.arguments]
  apply WP.spec_bind (roles.locate_spec (key := 12#usize) (role := "typeArguments") all node rfl)
  intro got found
  cases found with
  | none absent =>
    rw [(Full.CheckView.absence _ _ absent).2]
    exact count_spec all node on hdr
  | @some slot pos =>
    apply WP.spec_bind (group_spec all node pos)
    intro list rel
    generalize n.itemsAt "typeArguments" = value at rel ⊢
    cases rel with
    | none => exact count_spec all node on hdr
    | some => exact report_spec (marks.emit_call_type_spec _ _ hdr.span)

private theorem module_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (path : (projection (specSource src) x).Path s fs)
    {info : Header} (hdr : HeaderRel info n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    module src x h info.tag s ⦃ r => Found r
      (Full.Modules.module env n (Full.CheckCursor.path fs)) ⦄ := by
  rw [module, Full.Modules.module]
  apply WP.spec_bind (external.specifier_spec all node hdr)
  intro got found
  generalize n.externalSpecifier = value at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some key source present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨word, rfl, good⟩
    simp only [text_eq, good.tag, Std.bind_ok, Option.bind_some]
    cases source.kind == .stringLiteral with
    | true => exact (WP.spec_ok _).mpr .none
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (container.owner_spec all path 0#usize)
      intro owner above
      change _ = (Full.CheckCursor.path fs).head?.map (·.parent.kind) at above
      generalize (Full.CheckCursor.path fs).head? = up at above ⊢
      cases up with
      | none =>
        cases owner with
        | none => exact (WP.spec_ok _).mpr .none
        | some => cases above
      | some a =>
        cases owner with
        | none => cases above
        | some tag =>
          have eq : tag.view = a.parent.kind := Option.some.inj above
          simp only [scope_eq, eq, Std.bind_ok, Option.map_some, Option.bind_some]
          cases Full.Modules.scope a.parent.kind with
          | false => exact (WP.spec_ok _).mpr .none
          | true =>
            simp only [↓reduceIte]
            apply WP.spec_bind (operand.span_spec src all present env bytes kind)
            intro span at_
            rw [← at_]
            cases span with
            | none => exact (WP.spec_ok _).mpr .none
            | some => exact report_spec (marks.emit_module_spec _ _ rfl)

theorem check_import_argument_ready (all : Complete (specSource src) x)
    (node : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_import_argument src x h info s ⦃ r => Found r
      (Full.ChoiceImportArgument.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.importArgumentIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [Full.Modules.argument_eq, check_import_argument, Full.Modules.argumentSteps]
  simp only [import_type_eq, call_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .importType with
  | true => exact type_argument_spec all node
  | false =>
    by_cases on : n.kind = .callExpression
    · rw [beq_iff_eq.mpr on]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (target_spec all node)
      rintro _ rfl
      rw [bytes]
      cases (n.atRole "expression").any (Full.importTarget (specSource src)) with
      | false => exact (WP.spec_ok _).mpr .none
      | true => exact arguments_spec all node on hdr
    · rw [beq_eq_false_iff_ne.mpr on]
      exact module_spec all node path hdr env bytes kind

theorem check_import_argument_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_import_argument src x h info s ⦃ r => Found r
      (Full.ChoiceImportArgument.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_import_argument_ready (complete_file valid) incoming hdr path f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind)

end seedbed_typescript.check.import_argument
