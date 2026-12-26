import Proofs.TypeScript.Check.FullAngleAccess
import Proofs.TypeScript.Check.FullMethodObject
import Proofs.TypeScript.Check.FullChoiceAngleListMarks
import Proofs.TypeScript.Lexical.Scan
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.angle_list

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

abbrev Found := Reports Full.ChoiceAngleList.group

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}
  {m : ListMeta} {xs : Initial.Items Full.Node} {env : Full.CheckEnv}

theorem previous_spec (i : Usize) : previous i ⦃ r => r.val = i.val - 1 ⦄ := by
  rw [previous]
  apply (WP.spec_ok _).mpr
  change (BitVec.ofNat UScalarTy.Usize.numBits (max 0 (i.val - 1))).toNat = i.val - 1
  rw [BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.bv.isLt)

private theorem greater_eq (k : token.TokenKind) :
    greater k = ok (specTokenKind k == .greater) := by
  cases k <;> rfl

private theorem empty_spec (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind)
    (shape : specSpan m.span = xs.span) (count : m.count.val = xs.values.length) :
    empty src x m ⦃ r => r.map specSpan = Full.emptyAngles env xs ⦄ := by
  rw [empty, Full.emptyAngles]
  split
  next ne =>
    have off : xs.values.isEmpty = false := by
      cases hxs : xs.values with
      | nil =>
        rw [hxs, List.length_nil] at count
        exact False.elim (bne_iff_ne.mp ne (by scalar_tac))
      | cons => rfl
    rw [off]
    exact (WP.spec_ok _).mpr rfl
  next eq =>
    have on : xs.values.isEmpty = true := by
      have none : m.count = 0#usize := by
        by_contra other
        exact eq (bne_iff_ne.mpr other)
      have zero : xs.values.length = 0 := by rw [← count, none]; rfl
      rw [List.length_eq_zero_iff.mp zero]
      rfl
    rw [on, SourceFile.kind, Std.bind_ok]
    apply WP.spec_bind (parser.full.file.mode_spec x.source_kind)
    intro mode hm
    apply WP.spec_bind (scanner.scan_correct src m.span.stop .TypeDelimiter mode)
    intro result read
    simp only [specGoal] at read
    simp only [bytes, ← shape, specSpan, ← kind, hm, ← read]
    cases result with
    | Err => exact (WP.spec_ok _).mpr rfl
    | Ok t =>
      simp only [greater_eq, Std.bind_ok, specScan, specToken]
      cases specTokenKind t.kind == .greater with
      | false => exact (WP.spec_ok _).mpr rfl
      | true =>
        apply WP.spec_bind (previous_spec m.span.start)
        intro start ok
        apply (WP.spec_ok _).mpr
        rw [← ok]
        rfl

private theorem diagnose_spec (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind)
    (shape : specSpan m.span = xs.span) (count : m.count.val = xs.values.length)
    (trailing : m.trailing_comma = xs.trailingComma) (params : Bool) :
    diagnose src x m params ⦃ r => Found r (Full.Angles.diagnose env params xs) ⦄ := by
  rw [diagnose, Full.Angles.diagnose, trailing]
  have next : (do
      let found ← empty src x m
      match found with
      | none => ok none
      | some span =>
        if params then do
          let hit ← marks.emit_empty_parameters span
          ok (some hit)
        else do
          let hit ← marks.emit_empty_arguments span
          ok (some hit)) ⦃ r => Found r (do
          let span ← Full.emptyAngles env xs
          if params then return (⟨"empty_parameters", by decide⟩, span)
          return (⟨"empty_arguments", by decide⟩, span)) ⦄ := by
    apply WP.spec_bind (empty_spec bytes kind shape count)
    intro answer eq
    rw [← eq]
    cases answer with
    | none => exact (WP.spec_ok _).mpr .none
    | some span =>
      cases params
      · exact method_check.report_spec (marks.emit_empty_arguments_spec span _ rfl)
      · exact method_check.report_spec (marks.emit_empty_parameters_spec span _ rfl)
  cases params with
  | true => exact next
  | false =>
    cases xs.trailingComma with
    | false => exact next
    | true =>
      apply WP.spec_bind (previous_spec m.span.stop)
      intro start eq
      have stop : m.span.stop.val = xs.span.stop := congrArg Span.stop shape
      have span : specSpan ⟨start, m.span.stop⟩ = ⟨xs.span.stop - 1, xs.span.stop⟩ := by
        simp only [specSpan, eq, stop]
      exact method_check.report_spec (marks.emit_trailing_arguments_spec _ _ span)

private theorem report_list {key : Usize} {role : String} (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    (known : Full.CheckView.roleKey key.val = some role) (params : Bool) :
    group src x h key params ⦃ r => Found r
      ((n.itemsAt role).bind (Full.Angles.diagnose env params)) ⦄ := by
  rw [group]
  apply WP.spec_bind (roles.locate_spec all incoming known)
  intro got found
  cases found with
  | none off =>
    rw [(Full.CheckView.absence _ _ off).2]
    exact (WP.spec_ok _).mpr .none
  | some pos =>
    apply WP.spec_bind (check_view.group_spec all incoming pos)
    intro r rel
    generalize n.itemsAt role = answer at rel ⊢
    cases rel with
    | none => exact (WP.spec_ok _).mpr .none
    | some shape count trailing => exact diagnose_spec bytes kind shape count trailing params

theorem check_angle_list_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) {info : Header} (hdr : HeaderRel info n)
    (_path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_angle_list src x h info s ⦃ r => Found r
      (Full.ChoiceAngleList.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.angleIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_angle_list, Full.Angles.classifier]
  have parameters := report_list (key := 19#usize) (role := "typeParameters")
    all incoming bytes kind rfl true
  simp only [accessor_check.class_like_eq, signatures.signature_eq, hdr.tag, Std.bind_ok, bytes]
  cases n.kind.classLike with
  | true => exact parameters
  | false =>
    cases n.kind.signature with
    | true => exact parameters
    | false =>
      apply WP.spec_bind (arguments_spec all incoming hdr)
      rintro _ rfl
      cases Full.checksArguments (specSource src) n with
      | false => exact (WP.spec_ok _).mpr .none
      | true =>
        exact report_list (key := 12#usize) (role := "typeArguments")
          all incoming bytes kind rfl false

theorem check_angle_list_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_angle_list src x h info s ⦃ r => Found r
      (Full.ChoiceAngleList.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_angle_list_ready (complete_file valid) incoming hdr path f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind)

end seedbed_typescript.check.angle_list
