import Proofs.TypeScript.Check.FullUniqueOwner
import Proofs.TypeScript.Check.FullOperandScan
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.type_operator_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
    {env : Full.CheckEnv} {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem unique_eq (w : token.TokenKind) : unique w = ok (specTokenKind w == .kwUnique) := by
  cases w <;> rfl

private theorem symbol_eq (t : Tag) : symbol t = ok (t.view == .symbolKeyword) := by
  cases t <;> rfl

private theorem immutable_spec {ty : Header} {operand : Full.Node} (hdr : HeaderRel ty operand)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) (start : Usize) :
    immutable src x start ty ⦃ r => Found r
      (if operand.kind == .arrayType || operand.kind == .tupleType then none
       else (Full.OperandCheck.tokenAt env start.val).map fun span =>
        (⟨"readonly", by decide⟩, span)) ⦄ := by
  simp only [immutable, tuple.array_eq, tuple.tuple_eq, hdr.tag, Std.bind_ok]
  by_cases a : (operand.kind == .arrayType) = true
  · simp only [a, Bool.true_or, ↓reduceIte]
    exact (WP.spec_ok _).mpr .none
  · by_cases b : (operand.kind == .tupleType) = true
    · simp only [a, b, Bool.false_eq_true, Bool.or_true, ↓reduceIte]
      exact (WP.spec_ok _).mpr .none
    · simp only [a, b, Bool.false_eq_true, Bool.or_false, ↓reduceIte]
      apply WP.spec_bind (check.operand.token_at_spec src x start env bytes kind)
      intro got eq
      rw [← eq]
      cases got with
      | none => exact (WP.spec_ok _).mpr .none
      | some span => exact method_check.report_spec (marks.emit_readonly_spec span _ rfl)

private theorem operation_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    (on : n.kind = .typeOperator) :
    check_type_operator_check src x h info s ⦃ r => Found r
      (Full.typeOperatorIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  obtain ⟨span, tag, fields, flags⟩ := n
  change tag = .typeOperator at on
  subst tag
  cases fields with
  | token op allowed more =>
    cases more with
    | child operand last =>
      cases last
      rw [check_type_operator_check, Full.TypeOperator.classifier]
      have equal : info.tag.view = .typeOperator := hdr.tag
      simp only [tuple.operator_eq, equal, Std.bind_ok, beq_self_eq_true, ↓reduceIte]
      apply WP.spec_bind (all.fields incoming 0#usize)
      intro got rel
      change Read (specSource src) x got (some ⟨"operator", .token (some op)⟩) at rel
      cases rel with
      | cell _ val =>
        obtain ⟨word, key, decoded⟩ := tuple.token_value val
        simp only [key]
        apply WP.spec_bind (roles.read_spec (key := 6#usize) (role := "type") all incoming rfl)
        intro typ seen
        change roles.Viewed typ (some operand) at seen
        cases seen with
        | @some ty _ ht =>
          have loc : specSpan info.span = span := hdr.span
          simp only [tuple.readonly_token_eq, unique_eq, decoded, Std.bind_ok,
            Full.TypeOperator.classify, ← loc]
          cases op == .kwReadonly with
          | true => exact immutable_spec ht bytes kind info.span.start
          | false =>
            cases op == .kwUnique with
            | false => exact (WP.spec_ok _).mpr .none
            | true =>
              simp only [symbol_eq, ht.tag, Std.bind_ok]
              cases operand.kind == .symbolKeyword with
              | false => exact method_check.report_spec (marks.emit_symbol_spec ty.span _ ht.span)
              | true => exact outside_spec all path info.span

theorem check_type_operator_check_ready (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs)
    (env : Full.CheckEnv) (bytes : env.src = specSource src)
    (kind : x.source_kind.spec = env.kind) :
    check_type_operator_check src x h info s ⦃ r => Found r
      (Full.ChoiceTypeOperatorCheck.group.classifier env ⟨n, Full.CheckCursor.path fs⟩) ⦄ := by
  change _ ⦃ r => Found r (Full.typeOperatorIssue env ⟨n, Full.CheckCursor.path fs⟩) ⦄
  by_cases on : n.kind = .typeOperator
  · exact operation_spec all incoming hdr path bytes kind on
  · rw [check_type_operator_check, Full.TypeOperator.off _ _ _ on]
    simp only [tuple.operator_eq, hdr.tag, Std.bind_ok, beq_eq_false_iff_ne.mpr on]
    exact (WP.spec_ok _).mpr .none

theorem check_type_operator_check_using {kind : parser.full.file.FileKind}
    {f : Full.SourceFile (specSource src) kind.spec} (valid : x.Valid (specSource src) kind f)
    (incoming : At (specSource src) x h n)
    {info : Header} (hdr : HeaderRel info n) (path : (projection (specSource src) x).Path s fs) :
    check_type_operator_check src x h info s ⦃ r => Found r
      (Full.ChoiceTypeOperatorCheck.group.classifier f.env ⟨n, Full.CheckCursor.path fs⟩) ⦄ :=
  check_type_operator_check_ready (complete_file valid) incoming hdr path f.env rfl
    (congrArg parser.full.file.FileKind.spec valid.fileKind)

end seedbed_typescript.check.type_operator_check
