import Proofs.TypeScript.Check.FullTypePath
import Proofs.TypeScript.Check.FullChoiceTypeContextMarks
import Proofs.TypeScript.Check.FullOperandScan
import Spec.TypeScript.Full.CheckTypeContextSteps
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.type_context

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

abbrev Found := Reports Full.ChoiceTypeContext.group

def Target.view : Target → Full.TypeContext.Target
  | .Mapped => .mapped
  | .Property => .property
  | .Infer => .infer
  | .Other => .other

theorem target_spec (t : Tag) : target t ⦃ r => r.view = Full.TypeContext.target t.view ⦄ := by
  cases t <;> simp only [target, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    exact (WP.spec_ok _).mpr rfl

private theorem named_eq (t : Tag) : named t = ok (Full.TypeContext.named t.view) := by
  cases t <;> rfl

private theorem constructor_eq (t : Tag) :
    constructor_tag t = ok (t.view == .«constructor») := by
  cases t <;> rfl

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
    {env : Full.CheckEnv} {info : Header}

private theorem position {mods : Option ListMeta} {xs : Option (Initial.Items Full.Node)}
    (hdr : HeaderRel info n) (rel : Group mods xs) :
    (match mods with
     | some m => m.span.stop
     | none => info.span.start).val =
      ((xs.map fun a => a.span.stop).getD n.span.start) := by
  cases rel with
  | none => exact congrArg Span.start hdr.span
  | some shape _ _ => exact congrArg Span.stop shape

private theorem member_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n) (hdr : HeaderRel info n)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    member src x h info ⦃ r => r.map specSpan = Full.TypeContext.member env n ⦄ := by
  simp only [member, named_eq, constructor_eq, hdr.tag, Std.bind_ok, Full.TypeContext.member]
  cases Full.TypeContext.named n.kind with
  | true =>
    apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all incoming rfl)
    intro got found
    generalize n.atRole "name" = key at found ⊢
    cases found with
    | none => exact (WP.spec_ok _).mpr rfl
    | some shape => exact (WP.spec_ok _).mpr (congrArg some shape.span)
  | false =>
    by_cases ctor : n.kind = .«constructor»
    · simp only [ctor, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (group_spec (k := 0#usize) (role := "modifiers")
        all incoming (by rw [ctor]; rfl))
      intro got found
      have start : (match got with
          | none => ok info.span.start
          | some mods => ok mods.span.stop) ⦃ i => i.val = Full.TypeContext.ctorStart n ⦄ := by
        have pos := position hdr found
        cases got <;> exact (WP.spec_ok _).mpr pos
      apply WP.spec_bind start
      intro i pos
      apply WP.spec_bind (operand.token_at_spec src x i env bytes kind)
      intro hit read
      rw [← pos, ← read, ← hdr.span]
      cases hit <;> exact (WP.spec_ok _).mpr rfl
    · simp only [beq_eq_false_iff_ne.mpr ctor, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).mpr (congrArg some hdr.span)

theorem report_spec (all : Complete (specSource src) x)
    (incoming : At (specSource src) x h n)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) (mapped : Bool) :
    report src x h mapped ⦃ r => Found r (Full.TypeContext.report env n mapped) ⦄ := by
  rw [report, Full.TypeContext.report, Full.TypeContext.member_eq]
  apply WP.spec_bind (roles.first_spec (key := 8#usize) (role := "members") all incoming rfl)
  intro got found
  generalize n.atRole "members" = head at found ⊢
  cases found with
  | none => exact (WP.spec_ok _).mpr .none
  | some present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨item, rfl, hdr⟩
    apply WP.spec_bind (member_spec all present hdr bytes kind)
    intro span eq
    simp only [Option.bind_some, ← eq]
    cases span with
    | none => exact (WP.spec_ok _).mpr .none
    | some range =>
      cases mapped
      · exact method_check.report_spec (marks.emit_mapped_property_spec range _ rfl)
      · exact method_check.report_spec (marks.emit_mapped_member_spec range _ rfl)

end seedbed_typescript.check.type_context
