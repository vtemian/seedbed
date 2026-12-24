import Proofs.TypeScript.Check.FullModuleReads
import Proofs.TypeScript.Check.FullOperand
import Proofs.TypeScript.Check.FullMethodObject
import Spec.TypeScript.Full.CheckDeclareSteps
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.ambient_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

private theorem declare_eq (t : Tag) : declare t = ok (t.view == .declareKeyword) := by
  cases t <;> rfl

private def finder (x : SourceFile) (h : Handle) (slot : Usize) : Finder text.Span where
  run i := declared_loop i x h slot
  test _ info := declare info.tag
  out info := info.span

private theorem unroll (x : SourceFile) (h : Handle) (slot : Usize) :
    (finder x h slot).Unroll x h slot := by
  intro i
  simp only [finder]
  rw [declared_loop]
  rfl

theorem declared_spec {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
    (all : Complete src x) (node : At src x h n) {slot : Usize}
    (pos : (n.kind.layout.map Full.Slot.name)[slot.val]? = some "modifiers") :
    declared x h slot ⦃ r => r.map specSpan =
      Full.Declares.declared (n.childrenAt "modifiers") ⦄ := by
  apply WP.spec_mono (Finder.spec (finder x h slot) all node pos (unroll x h slot)
    (·.kind == .declareKeyword) (by
      intro k v info _ good
      simp only [finder, declare_eq, good.tag]
      exact (WP.spec_ok _).mpr rfl) 0#usize)
  rintro _ ⟨got, rfl, seen⟩
  change roles.Viewed got ((n.childrenAt "modifiers").find? _) at seen
  rw [Full.Declares.declared]
  generalize (n.childrenAt "modifiers").find? _ = answer at seen ⊢
  cases seen with
  | none => rfl
  | some good => exact congrArg some good.span

end seedbed_typescript.check.ambient_check
