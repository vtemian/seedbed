import Proofs.TypeScript.Parser.FullCheckLookup
import Spec.TypeScript.Full.CheckEnum
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check

open Spec.TypeScript
open parser.full.check_stack parser.full.check_view parser.full.source_file

private theorem enum_eq (tag : Tag) : is_enum_member tag = ok (tag.view == .enumMember) := by
  cases tag <;> rfl

private theorem private_eq (tag : Tag) :
    is_private_identifier tag = ok (tag.view == .privateIdentifier) := by
  cases tag <;> rfl

theorem check_enum_member_check_using {src : Source} {file : SourceFile}
    {h : Handle} {n : Full.Node} (all : Complete src file) (incoming : At src file h n) :
    check_enum_member_check file h ⦃ r => r.map specSpan = n.privateEnumName ⦄ := by
  unfold check_enum_member_check
  apply WP.spec_bind (all.header incoming)
  rintro _ ⟨info, rfl, parent⟩
  simp only [enum_eq, parent.tag, Std.bind_ok, beq_iff_eq]
  split
  next on =>
    obtain ⟨key, slot, named, result⟩ := Full.EnumCheck.member on
    have lookup := atRole_spec (k := 0#usize) all incoming slot
    change child file h 0#usize 0#usize ⦃ r => ChildView src file r (n.atRole "name") ⦄ at lookup
    rw [named] at lookup
    apply WP.spec_bind lookup
    intro found left
    cases left with
    | some present =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨item, rfl, hkey⟩
      simp only [private_eq, hkey.tag, Std.bind_ok, result]
      split
      · exact (WP.spec_ok _).mpr (congrArg some hkey.span)
      · exact (WP.spec_ok _).mpr rfl
  next off =>
    rw [Full.EnumCheck.off off]
    exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check
