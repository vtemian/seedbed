import Proofs.TypeScript.Check.FullSignatureReads
import Proofs.TypeScript.Check.FullChoiceReceiverCheckMarks
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.receiver_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open signatures

private abbrev Found := Reports Full.ChoiceReceiverCheck.group

private theorem restricted_spec (tag : Tag) (s : text.Span) :
    restricted tag s ⦃ r => Found r (Full.Signatures.restricted (specSpan s) tag.view) ⦄ := by
  cases tag <;> simp only [restricted, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    first
    | exact (WP.spec_ok _).mpr .none
    | (apply WP.spec_bind (marks.emit_constructor_spec s _ rfl)
       intro _ rel
       exact (WP.spec_ok _).mpr rel)
    | (apply WP.spec_bind (marks.emit_arrow_spec s _ rfl)
       intro _ rel
       exact (WP.spec_ok _).mpr rel)
    | (apply WP.spec_bind (marks.emit_accessor_spec s _ rfl)
       intro _ rel
       exact (WP.spec_ok _).mpr rel)

theorem placed_spec (a b : text.Span) :
    placed a b ⦃ r => r = (specSpan a == specSpan b) ⦄ := by
  rw [placed]
  split <;> apply (WP.spec_ok _).mpr <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [beq_iff_eq, specSpan, Span.mk.injEq, decide_eq_true_eq, Bool.false_eq_true] <;>
    scalar_tac

private theorem owner_issue_spec {src : Source} {x : SourceFile}
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (all : Complete src x) (path : (projection src x).Path s fs)
    (n : Full.Node) (span : text.Span) (he : specSpan span = n.span) :
    owner_issue x s span ⦃ r => Found r
      (Full.Signatures.receiver n (Full.CheckCursor.path fs)) ⦄ := by
  rw [owner_issue, Full.Signatures.receiver]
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
        apply WP.spec_bind (roles.read_spec (key := 20#usize) (role := "parameters") all present rfl)
        intro ps seen
        generalize a.parent.atRole "parameters" = firstParam at seen ⊢
        cases seen with
        | none => exact (WP.spec_ok _).mpr .none
        | @some first p ok =>
          apply WP.spec_bind (placed_spec first.span span)
          intro b eq
          rw [ok.span, he] at eq
          subst b
          simp only [Option.bind_some, bne]
          by_cases same : (p.span == n.span) = true
          · have emit := restricted_spec info.tag span
            rw [hdr.tag, he] at emit
            simp only [same]
            exact emit
          · have diff := Bool.eq_false_iff.mpr same
            simp only [diff]
            apply WP.spec_bind (marks.emit_placement_spec _ _ he)
            intro _ rel
            exact (WP.spec_ok _).mpr rel

private theorem parameter_eq (tag : Tag) : parameter tag = ok (tag.view == .parameter) := by
  cases tag <;> rfl

theorem check_receiver_check_ready {src : Slice U8} {file : SourceFile}
    (all : Complete (specSource src) file) {h : Handle} {n : Full.Node}
    (incoming : At (specSource src) file h n)
    {info : Header} (hdr : HeaderRel info n) {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) file).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src) :
    check_receiver_check src file h info s ⦃ r => Found r
      (Full.ChoiceReceiverCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.receiverIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  rw [check_receiver_check, Full.Signatures.receiver_eq, Full.Node.receiver]
  simp only [parameter_eq, hdr.tag, Std.bind_ok]
  cases n.kind == .parameter with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all incoming rfl)
    intro got rel
    generalize n.atRole "name" = key at rel ⊢
    cases rel with
    | none => exact (WP.spec_ok _).mpr .none
    | @some k id present =>
      simp only [identifier_eq src present .This "this" rfl, identifier_eq src present .New "new" rfl,
        Std.bind_ok, Option.any, Bool.true_and]
      have owner := owner_issue_spec all path n info.span hdr.span
      rw [bytes]
      cases id.identifierIs (specSource src) "this" <;>
        cases id.identifierIs (specSource src) "new" <;>
          first | exact owner | exact (WP.spec_ok _).mpr .none

theorem check_receiver_check_using {src : Slice U8} {file : SourceFile}
    {kind : parser.full.file.FileKind} {f : Full.SourceFile (specSource src) kind.spec}
    (valid : file.Valid (specSource src) kind f) {h : Handle} {n : Full.Node}
    (incoming : At (specSource src) file h n)
    {info : Header} (hdr : HeaderRel info n) {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) file).Path s fs) :
    check_receiver_check src file h info s ⦃ r => Found r
      (Full.ChoiceReceiverCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_receiver_check_ready (complete_file valid) incoming hdr path f.env rfl

end seedbed_typescript.check.receiver_check
