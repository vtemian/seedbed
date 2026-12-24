import Proofs.TypeScript.Parser.DriverClassFieldRead
import Proofs.TypeScript.Parser.DriverGroupsStatic
import Proofs.TypeScript.Parser.FullJumpValue
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_field

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {id : Full.Node} {bang ty : Option Full.Node} {first : Initial.Derivation}

private theorem none_eq {a : Option full.NodeId} {v : Option Full.Node}
    (h : Opt src t a v) : core.option.Option.is_none a = v.isNone := by
  cases a with
  | none => cases h; rfl
  | some i =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl

private theorem termination_eq (n : Nat) (x : Token) :
    (Initial.termination .statement n x).isNone = !(Initial.termination .statement 0 x).isSome := by
  unfold Initial.termination
  split
  · rfl
  cases Initial.insertion .statement x <;> rfl

theorem Ready.issue_spec (h : Ready src s t head ctx id bang ty first)
    {i : Option full.NodeId} {v : Option Full.Node} (hi : Opt src t i v)
    (x : token.Token) :
    issue t head i x ⦃ r => r.map (·.val) = Full.fieldIssue ctx id ty v (specToken x) ⦄ := by
  obtain ⟨_, selected, eq⟩ := file.result_of_spec
    (groups_static.selected_spec .Identifier h.binding.2.2)
  rw [eq, groups_static.findKeyword_eq] at selected
  obtain ⟨_, line, rfl⟩ := file.result_of_spec (token.Token.preceding_line_break_spec x)
  have probe : head.q.context.type_probe = ctx.flags.typeProbe := by rw [h.context]; rfl
  have check := none_eq h.annotation
  have init := none_eq hi
  have ending := termination_eq id.span.stop (specToken x)
  simp only [issue, Full.fieldIssue, probe, selected, groups_static.Query.kind, check, init, line,
    kind_eq, jump.ends_statement_eq, ending, Std.bind_ok, WP.spec_ok,
    show (specToken x).kind = specTokenKind x.kind by rfl,
    show specTokenKind .LeftParen = .leftParen by rfl, show specTokenKind .At = .at by rfl]
  cases ctx.flags.typeProbe
  case true => rfl
  by_cases paren : specTokenKind x.kind = .leftParen
  · simp [paren]
  by_cases atSign : specTokenKind x.kind = .at <;>
    cases (specToken x).precedingLineBreak <;> simp [paren, atSign] <;>
    cases (id.kind == .identifier) <;> cases ty.isNone <;> cases v.isNone <;>
    cases (Initial.termination .statement 0 (specToken x)).isSome <;>
    simp [h.binding.2.1, specSpan]

end seedbed_typescript.parser.driver.class_field
