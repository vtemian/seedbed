import Proofs.TypeScript.Check.FullGenericBefore
import Proofs.TypeScript.Check.FullOperandScan
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.generic_parameter

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem parameter_eq (tag : Tag) : parameter tag = ok (tag.view == .typeParameter) := by
  cases tag <;> rfl

private theorem role_eq {r : Role} {key : String} (hr : RoleRel r key) :
    r = 19#usize ↔ key = "typeParameters" := by
  constructor
  · intro eq
    subst r
    exact Option.some.inj (hr.symm.trans (show Full.CheckView.roleKey (19#usize).val =
      some "typeParameters" from rfl))
  · intro eq
    subst key
    have same := Full.CheckView.role_injective hr
      (show Full.CheckView.roleKey (19#usize).val = some "typeParameters" from rfl)
    change (r : Usize) = 19#usize
    scalar_tac

private theorem parameter_name_spec {span : text.Span} {frame : Frame} {a : Full.Node}
    {role : String} (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (hp : specSpan span = n.span)
    (parent : At (specSource src) x frame.parent a) (hr : RoleRel frame.role role)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    parameter_name src x h frame span ⦃ r => Found r
      ((n.atRole "name").bind (Full.Generics.tail env ⟨a, role⟩ n)) ⦄ := by
  rw [parameter_name]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all incoming rfl)
  intro got found
  generalize n.atRole "name" = result at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | @some info v hdr =>
    apply WP.spec_bind (reserved_type_name.decoded_spec hdr src)
    intro decoded valid
    simp only [reserved_type_name.reserved_eq valid, Std.bind_ok, Option.bind_some,
      Full.Generics.tail, Full.Generics.reserved_eq, bytes]
    by_cases word : (v.decodedName (specSource src)).any Full.Generics.reserved = true
    · simp only [word, ↓reduceIte]
      exact method_check.report_spec (marks.emit_reserved_spec info.span _ hdr.span)
    simp only [word, Bool.false_eq_true, ↓reduceIte]
    apply WP.spec_bind (roles.read_spec (key := 10#usize) (role := "expression")
      all incoming rfl)
    intro expr exprView
    generalize n.atRole "expression" = expression at exprView ⊢
    cases exprView with
    | @some e t he =>
      apply WP.spec_bind (operand.token_at_spec src x e.span.start env bytes kind)
      intro mark ok
      have start : e.span.start.val = t.span.start := congrArg Span.start he.span
      dsimp only
      rw [← start, ← ok]
      cases mark with
      | none => exact (WP.spec_ok _).mpr .none
      | some span => exact method_check.report_spec (marks.emit_constraint_spec span _ rfl)
    | none =>
      by_cases on : frame.role = 19#usize
      · have roleName := (role_eq hr).mp on
        simp only [on, roleName, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true]
        apply WP.spec_bind (before_spec (find := ⟨frame.parent, span.start, decoded⟩)
          all parent valid)
        intro st totals
        have finish := finish_spec (v := v) all incoming hp hdr.span st
        change st.view = Full.Generics.before (specSource src) _ span.start.val _ _ at totals
        rw [totals] at finish
        have start : span.start.val = n.span.start := congrArg Span.start hp
        rw [start] at finish
        exact finish
      · have off : role ≠ "typeParameters" := mt (role_eq hr).mpr on
        simp only [bne, beq_eq_false_iff_ne.mpr on, beq_eq_false_iff_ne.mpr off, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte]
        exact (WP.spec_ok _).mpr .none

theorem check_generic_parameter_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_generic_parameter src x h info s ⦃ r => Found r
      (Full.ChoiceGenericParameter.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.genericIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_generic_parameter, Full.Generics.classifier]
  simp only [parameter_eq, hdr.tag, Std.bind_ok, beq_iff_eq, List.head?_eq_getElem?]
  by_cases on : n.kind = .typeParameter
  · simp only [on, ↓reduceIte]
    apply WP.spec_bind (path.ancestor 0#usize)
    intro frame rel
    change (projection (specSource src) x).Parent frame (Full.CheckCursor.path fs)[0]? at rel
    generalize (Full.CheckCursor.path fs)[0]? = answer at rel ⊢
    cases rel with
    | none => exact (WP.spec_ok _).mpr Reports.none
    | @some b parent role atParent hr =>
      apply WP.spec_bind (all.header atParent)
      rintro _ ⟨owner, rfl, ownerHdr⟩
      apply WP.spec_bind (modifiers_spec all incoming on owner.tag)
      intro hit hhit
      rw [ownerHdr.tag] at hhit
      simp only [Option.bind_eq_bind, Option.bind_some, Full.Generics.inspect]
      generalize Full.genericModifiers parent.kind [] (n.childrenAt "modifiers") = verdict at hhit ⊢
      cases hhit with
      | none => exact parameter_name_spec all incoming hdr.span atParent hr env bytes kind
      | hit mem span => exact (WP.spec_ok _).mpr (.hit mem span)
  · simp only [on, ↓reduceIte]
    exact (WP.spec_ok _).mpr .none

theorem check_generic_parameter_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_generic_parameter src x h info s ⦃ r => Found r
      (Full.ChoiceGenericParameter.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_generic_parameter_ready (complete_file valid) incoming hdr path f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind)

end seedbed_typescript.check.generic_parameter
