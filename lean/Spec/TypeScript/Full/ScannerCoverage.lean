import Spec.TypeScript.Full.Reach
import Spec.TypeScript.Full.SelectionReplay

namespace Spec.TypeScript.Full.ScannerCoverage

open Initial.Graph

def owner : Goal → Rule
  | .normal => .binding_identifier
  | .regex => .literal
  | .typeDelimiter => .type_arguments
  | .jsxTag => .jsx_tag_name
  | .templateStart => .template_expression
  | .templateContinuation => .template_span
  | .taggedTemplateContinuation => .tagged_template_span
  | .jsxChild => .jsx_child
  | .jsxAttribute => .jsx_attribute_value
  | .jsdocNamepath => .jsdoc_namepath_type

def supported (mode : Mode) : Goal → Bool
  | .jsxTag | .jsxChild | .jsxAttribute => mode == .tsx
  | _ => true

def consumes : Target → Option Goal
  | .tok _ .eof => none
  | .tok g _ | .name g _ => some g
  | _ => none

private def reads (r : Rule) (mode : Mode) (g : Goal) (entry : Option Nat) : Bool :=
  match grammar r with
  | none => false
  | some body =>
    match inspect none [] (body.inJSDoc entry) with
    | .error _ => false
    | .ok info => info.edges.any fun e =>
      Initial.enabled r e.label (.root mode) &&
        decide (Step.look ∉ e.path ∧ consumes e.target = some g)

private theorem reads_owner (mode : Mode) (g : Goal) (entry : Option Nat) :
    reads (owner g) mode g entry = supported mode g := by
  cases g <;> cases mode <;> cases entry <;> with_unfolding_all rfl

theorem reachable (kind : FileKind) (pass : FilePass) (g : Goal) (entry : Option Nat)
    (h : supported kind.mode g = true) :
    Reach grammar .statement_list_item (owner g) ∧
    ∃ (body : Initial.Grammar.body Value (owner g)) (info : Info (owner g)),
      grammar (owner g) = some body ∧ inspect none [] (body.inJSDoc entry) = .ok info ∧
      ∃ e ∈ info.edges, Initial.enabled (owner g) e.label (pass.context kind) = true ∧
        Step.look ∉ e.path ∧ consumes e.target = some g := by
  refine ⟨(element_reach _).mpr (by cases g <;> rfl), ?_⟩
  have hr := (reads_owner kind.mode g entry).trans h
  unfold reads at hr
  split at hr
  · contradiction
  next body hb =>
    split at hr
    · contradiction
    next info hi =>
      obtain ⟨e, mem, he⟩ := List.any_eq_true.mp hr
      obtain ⟨active, use⟩ := Bool.and_eq_true_iff.mp he
      refine ⟨body, info, hb, hi, e, mem, ?_, of_decide_eq_true use⟩
      simpa only [Initial.enabled, Initial.Context.root, FilePass.context_mode] using active

def fileName : FileKind → String
  | .ts => "a.ts"
  | .tsx => "a.tsx"
  | .mts => "a.mts"
  | .cts => "a.cts"
  | .dts => "a.d.ts"
  | .dmts => "a.d.mts"
  | .dcts => "a.d.cts"

theorem fileKinds (kind : FileKind) :
    FileKind.ofName (fileName kind) = some kind ∧
    FilePass.first.context kind = ⟨kind.mode, { ambient := kind.ambient }⟩ ∧
    FilePass.reparse.context kind = ⟨kind.mode, {
      ambient := kind.ambient
      strict := true
      externalModule := true
      awaitContext := !kind.ambient }⟩ := by
  cases kind <;> decide +kernel

theorem eof {src : Source} {kind : FileKind} {again pos} {cursor : FileCursor src kind}
    (s : Selected again pos cursor) :
    s.eof.goal = .normal ∧ s.eof.kind = .eof ∧ s.eof.span = ⟨src.length, src.length⟩ := by
  obtain ⟨hs, he⟩ := s.valid.scannedEof
  obtain ⟨hv, hg, _⟩ := Initial.scan_valid hs
  exact ⟨hg, he, by simpa [he] using hv.2.2⟩

end Spec.TypeScript.Full.ScannerCoverage
