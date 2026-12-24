import Proofs.TypeScript.Parser.FullCheckEdges
import Proofs.TypeScript.Parser.FullCheckLookup
import Proofs.TypeScript.Parser.FullCheckSynthetic
import Proofs.TypeScript.Parser.FullCheckOrdinary
import Proofs.TypeScript.Parser.FullCheckForwarded
import Proofs.TypeScript.Parser.FullCheckChainRows
import Proofs.TypeScript.Parser.FullCheckCallRows
import Proofs.TypeScript.Parser.FullCheckArrowFields
import Proofs.TypeScript.Parser.FullCheckObjectTail
import Proofs.TypeScript.Parser.FullCheckFunctionFields
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

private theorem normal (d : Decoded src x i raw v) (supported : Ordinary raw.kind) :
    Ready src x i v := by
  obtain ⟨headerSpec, slotsSpec⟩ := ordinary_spec d supported
  apply Inline.ready d
  · constructor
    · unfold part.direct_header
      generalize eq : raw.kind = tag at supported ⊢
      cases tag <;> first | exact False.elim supported | exact headerSpec
    · intro slot
      unfold part.inline_field
      generalize eq : raw.kind = tag at supported ⊢
      cases tag <;> first | exact False.elim supported | exact slotsSpec slot
  · generalize eq : raw.kind = tag at supported ⊢
    cases tag <;> first | rfl | exact False.elim supported

private theorem choose (d : Decoded src x i raw v) (ih : Earlier src x i) :
    Ready src x i v := by
  by_cases supported : Ordinary raw.kind
  · exact normal d supported
  generalize eq : raw.kind = tag at supported
  cases tag <;> try exact False.elim (supported True.intro)
  case ModifiedClassMember => exact modified_class d eq ih
  case ModifiedTypeMember => exact modified_member d eq ih
  case ModifiedParameter => exact modified_parameter d eq ih
  case ModifiedDeclaration => exact modified_declaration d eq ih
  case LoopDeclarations => exact loop_rows d eq ih
  case TypeOfImport => exact type_of_import d eq ih
  all_goals refine Inline.ready d ?_ (by rw [eq]; rfl)
  case SimpleArrow => exact simple_arrow d eq
  case ParenArrow => exact paren_arrow d eq
  case ConstructorType => exact constructor_type d eq
  case FunctionDeclaration => exact declaration_function d eq
  case FunctionExpression => exact expression_function d eq
  case MethodDeclaration => exact method_fields d eq
  case PropertyDeclaration => exact class_property d eq
  case PropertyAssignment => exact object_value d eq
  case ShorthandPropertyAssignment => exact short_value d eq
  case ValueGetter => exact accessor_fields d (.inl eq)
  case ValueSetter => exact accessor_fields d (.inr eq)
  case Constructor => exact constructor_fields d eq
  case Optional => exact optional_fields d eq
  case CallExpression => exact call_fields d eq
  case TaggedTemplateExpression => exact tagged_fields d eq
  case NewExpression => exact new_fields d eq
  case ThisParameter => exact this_parameter d eq
  case ForOfStatement => exact loop_await d eq
  case MissingTypeReference => exact virtual_reference d (.inl eq)
  case JsDocFunctionReference => exact virtual_reference d (.inr eq)

private theorem ready {i : NodeId} {v : Full.Node} (means : Means src x.parser i v) : Ready src x i v := by
  obtain ⟨raw, look, result⟩ := means.lookup
  apply choose (raw := raw) ⟨look, result⟩
  intro j w lt good
  exact ready good
termination_by i.val
decreasing_by exact lt

theorem represented {h : Handle} (p : Rep src x h v) : HeaderOk x h v ∧ FieldsOk src x h v := by
  cases p with
  | source tree => exact ⟨source_header tree, source_fields tree⟩
  | eof => exact ⟨eof_header x, eof_fields src x⟩
  | arena means =>
    obtain ⟨raw, look, result⟩ := means.lookup
    exact (ready means).arena (raw := raw) ⟨look, result⟩
  | ambient means =>
    obtain ⟨raw, look, result⟩ := means.lookup
    exact (ready means).ambient (raw := raw) ⟨look, result⟩
  | synthetic head shape => exact ⟨head, synthetic_fields shape⟩

theorem complete (src : Source) (x : SourceFile) : Complete src x where
  header p := (represented p.1).1
  fields p := (represented p.1).2

theorem complete_file {kind : file.FileKind} {f : Full.SourceFile src kind.spec}
    (_valid : x.Valid src kind f) : Complete src x := complete src x

end seedbed_typescript.parser.full.check_view
