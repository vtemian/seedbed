import Proofs.TypeScript.Check.FullChoiceMemberModifierMarks
import Proofs.TypeScript.Check.FullChoiceAccessorCheckBody
import Proofs.TypeScript.Check.FullDeclareReads
import Proofs.TypeScript.Check.FullSite
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.member_modifier

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open method_check (report_spec)

private abbrev Found := Reports Full.ChoiceMemberModifier.group

private theorem constructor_eq (t : Tag) : constructor t = ok (t.view == .«constructor») := by
  cases t <;> rfl

private theorem separate_eq (t : Tag) : separate t = ok (Full.Declares.separate t.view) := by
  cases t <;> rfl

private theorem type_member_eq (t : Tag) :
    type_member t = ok (Full.Declares.typeMember t.view) := by
  cases t <;> rfl

private theorem property_eq (t : Tag) : property t = ok (t.view == .propertyDeclaration) := by
  cases t <;> rfl

private theorem immutable_eq (t : Tag) : immutable t = ok (Full.Declares.immutable t.view) := by
  cases t <;> rfl

private theorem abstractable_eq (t : Tag) :
    abstractable t = ok (Full.Declares.abstractable t.view) := by
  cases t <;> rfl

private theorem module_scope_eq (t : Tag) :
    module_scope t = ok (Full.Declares.moduleScope t.view) := by
  cases t <;> rfl

private theorem named_kind {w : modifiers.Word} {k : Full.Kind} (names : modifiers.Names w k) :
    decorator w = ok (k == .decorator) ∧ readonly w = ok (k == .readonlyKeyword) := by
  cases names with
  | word same => cases w <;> cases same <;> exact ⟨rfl, rfl⟩
  | other off =>
    rw [modifiers.listed_off off (j := .decorator) rfl,
      modifiers.listed_off off (j := .readonlyKeyword) rfl]
    exact ⟨rfl, rfl⟩

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem constant_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    constant src x h info ⦃ r => r.map specSpan = Full.Declares.constant env n ⦄ := by
  rw [constant, Full.Declares.constant]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
  intro got found
  generalize n.atRole "name" = value at found ⊢
  cases found with
  | some good => exact (WP.spec_ok _).mpr (congrArg some good.span)
  | none =>
    simp only [constructor_eq, hdr.tag, Std.bind_ok]
    cases n.kind == .«constructor» with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      simp only [↓reduceIte]
      apply WP.spec_bind (roles.locate_spec (key := 2#usize) (role := "modifiers") all node rfl)
      intro got found
      cases found with
      | none absent =>
        rw [(Full.CheckView.absence _ _ absent).2]
        exact (WP.spec_ok _).mpr rfl
      | @some slot pos =>
        apply WP.spec_bind (group_spec all node pos)
        intro list rel
        generalize n.itemsAt "modifiers" = value at rel ⊢
        cases rel with
        | none => exact (WP.spec_ok _).mpr rfl
        | @some xs ns span count trailing =>
          have stop : xs.span.stop.val = ns.span.stop := congrArg Span.stop span
          have head : info.span.start.val = n.span.start := congrArg Span.start hdr.span
          rw [Option.bind_some, ← stop, ← head]
          apply WP.spec_bind (operand.token_at_spec src x xs.span.stop env bytes kind)
          intro word eq
          rw [← eq]
          cases word <;> exact (WP.spec_ok _).mpr rfl

private theorem placed_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) (outer : Tag) (m : Full.Node)
    {w : modifiers.Word} (names : modifiers.Names w m.kind) {span : text.Span}
    (at_ : specSpan span = m.span) :
    placed ⟨src, x, h, info, outer⟩ w span ⦃ r => Found r
      (Full.Declares.placed env m n outer.view) ⦄ := by
  rw [placed.eq_def, Full.Declares.placed]
  generalize m.kind = k at names ⊢
  cases names with
  | other off =>
    cases k <;> first | exact (WP.spec_ok _).mpr .none | cases off
  | word same =>
    have scopes : (do
        let b ← module_scope outer
        if b then do
          let i ← marks.emit_module_member span
          ok (some i)
        else ok none) ⦃ r => Found r (if Full.Declares.moduleScope outer.view then
          some (⟨"module_member", by decide⟩, m.span) else none) ⦄ := by
      simp only [module_scope_eq, Std.bind_ok]
      cases Full.Declares.moduleScope outer.view with
      | false => exact (WP.spec_ok _).mpr .none
      | true => exact report_spec (marks.emit_module_member_spec _ _ at_)
    cases w <;> cases same
    case word.Public.refl => exact scopes
    case word.Private.refl => exact scopes
    case word.Protected.refl => exact scopes
    case word.Static.refl => exact scopes
    case word.Override.refl => exact (WP.spec_ok _).mpr .none
    case word.Default.refl => exact (WP.spec_ok _).mpr .none
    case word.Async.refl => exact (WP.spec_ok _).mpr .none
    case word.Decorator.refl => exact (WP.spec_ok _).mpr .none
    case word.Accessor.refl =>
      simp only [property_eq, hdr.tag, Std.bind_ok]
      cases n.kind == .propertyDeclaration with
      | true => exact (WP.spec_ok _).mpr .none
      | false => exact report_spec (marks.emit_accessor_spec _ _ at_)
    case word.Readonly.refl =>
      simp only [immutable_eq, hdr.tag, Std.bind_ok]
      cases Full.Declares.immutable n.kind with
      | true => exact (WP.spec_ok _).mpr .none
      | false => exact report_spec (marks.emit_readonly_spec _ _ at_)
    case word.Abstract.refl =>
      simp only [abstractable_eq, hdr.tag, Std.bind_ok]
      cases Full.Declares.abstractable n.kind with
      | true => exact (WP.spec_ok _).mpr .none
      | false => exact report_spec (marks.emit_abstract_spec _ _ at_)
    case word.Export.refl =>
      simp only [accessor_check.class_like_eq, Std.bind_ok]
      cases outer.view.classLike with
      | false => exact (WP.spec_ok _).mpr .none
      | true => exact report_spec (marks.emit_class_member_spec _ _ at_)
    case word.Declare.refl =>
      simp only [accessor_check.class_like_eq, property_eq, hdr.tag, Std.bind_ok]
      cases outer.view.classLike with
      | false => exact (WP.spec_ok _).mpr .none
      | true =>
        cases n.kind == .propertyDeclaration with
        | true => exact (WP.spec_ok _).mpr .none
        | false => exact report_spec (marks.emit_class_member_spec _ _ at_)
    case word.Const.refl =>
      simp only [accessor_check.class_like_eq, Std.bind_ok]
      cases outer.view.classLike with
      | false => exact (WP.spec_ok _).mpr .none
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind (constant_spec all node hdr env bytes kind)
        intro got eq
        rw [← eq]
        cases got with
        | none => exact (WP.spec_ok _).mpr .none
        | some => exact report_spec (marks.emit_constant_spec _ _ rfl)

private theorem member_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) (outer : Tag) (m : Full.Node) {word : Header}
    (good : HeaderRel word m) :
    (do
      let kind ← modifiers.word word.tag
      let b1 ← decorator kind
      if b1 then ok none
      else
        let b2 ← separate info.tag
        if b2 then ok none
        else
          let b3 ← type_member info.tag
          if b3 then
            let b4 ← readonly kind
            if b4 then placed ⟨src, x, h, info, outer⟩ kind word.span
            else
              let i ← marks.emit_type_member word.span
              ok (some i)
          else placed ⟨src, x, h, info, outer⟩ kind word.span) ⦃ r => Found r
      (Full.Declares.member env m n outer.view) ⦄ := by
  rw [Full.Declares.member]
  apply WP.spec_bind (modifiers.word_spec word.tag)
  intro w names
  rw [good.tag] at names
  have last := placed_spec all node hdr env bytes kind outer m names good.span
  simp only [(named_kind names).1, (named_kind names).2, separate_eq, type_member_eq, hdr.tag,
    Std.bind_ok]
  cases m.kind == .decorator with
  | true => exact (WP.spec_ok _).mpr .none
  | false =>
    cases Full.Declares.separate n.kind with
    | true => exact (WP.spec_ok _).mpr .none
    | false =>
      cases Full.Declares.typeMember n.kind with
      | false => exact last
      | true =>
        cases m.kind == .readonlyKeyword with
        | true => exact last
        | false => exact report_spec (marks.emit_type_member_spec _ _ good.span)

theorem check_member_modifier_ready (all : Complete (specSource src) x)
    (_node : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_member_modifier src x h info s ⦃ r => Found r
      (Full.ChoiceMemberModifier.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.memberModifierIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [Full.Declares.member_eq, check_member_modifier, modifier]
  have near := path.ancestor 0#usize
  have first := signatures.parent_spec path 0#usize
  have second := signatures.parent_spec path 1#usize
  change _ ⦃ r => ChildView _ x r ((Full.CheckCursor.path fs).head?.map _) ⦄ at first
  change _ ⦃ r => ChildView _ x r (((Full.CheckCursor.path fs).drop 1).head?.map _) ⦄ at second
  generalize Full.CheckCursor.path fs = up at near first second ⊢
  obtain ⟨got, eq, rel⟩ := parser.file.result_of_spec near
  rw [eq, Std.bind_ok]
  cases up with
  | nil =>
    cases rel
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).mpr .none
  | cons a up =>
    obtain ⟨holder, label⟩ := a
    cases rel with
    | @some frame _ _ here role =>
      have same : frame.role = 2#usize ↔ label = "modifiers" := by
        obtain ⟨above, r⟩ := frame
        change r = 2#usize ↔ _
        constructor
        · intro eq
          subst r
          exact Option.some.inj (role.symm.trans
            (show Full.CheckView.roleKey (2#usize).val = some "modifiers" from rfl))
        · intro eq
          subst label
          have at_ := Full.CheckView.role_injective role
            (show Full.CheckView.roleKey (2#usize).val = some "modifiers" from rfl)
          change (r : Usize) = 2#usize
          scalar_tac
      by_cases on : label = "modifiers"
      · simp only [same.mpr on, decide_true, Std.bind_ok, ↓reduceIte]
        apply WP.spec_bind first
        intro owner found
        cases found with
        | some present =>
          apply WP.spec_bind (all.header present)
          rintro _ ⟨mark, rfl, good⟩
          apply WP.spec_bind second
          intro above found
          cases up with
          | nil =>
            cases found
            exact (WP.spec_ok _).mpr .none
          | cons b up =>
            cases found with
            | some top =>
              apply WP.spec_bind (all.header top)
              rintro _ ⟨outer, rfl, seen⟩
              rw [Full.Declares.memberSteps, on, ← seen.tag]
              exact member_spec all present good env bytes kind outer.tag n hdr
      · have off : ¬ frame.role = 2#usize := fun eq => on (same.mp eq)
        simp only [off, decide_false, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        cases up with
        | nil => exact (WP.spec_ok _).mpr .none
        | cons b up =>
          rw [Full.Declares.memberSteps, beq_eq_false_iff_ne.mpr on]
          exact (WP.spec_ok _).mpr .none

theorem check_member_modifier_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_member_modifier src x h info s ⦃ r => Found r
      (Full.ChoiceMemberModifier.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_member_modifier_ready (complete_file valid) incoming hdr path f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind)

end seedbed_typescript.check.member_modifier
