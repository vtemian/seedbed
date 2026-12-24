import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.AttributeEntryRun
import Spec.TypeScript.Full.ModuleAttributesEval

namespace Spec.TypeScript.Full

open Initial

def moduleSpecifierReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (expression : Reply Node) : Reply Node :=
  choiceReply (markReply .module_specifier "string" pos (attributeText src ctx pos))
    (markReply .module_specifier "expression" pos expression)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_moduleSpecifier :
    Doc.eval src.entry src.bytes call ctx pos moduleSpecifier =
      moduleSpecifierReply src ctx pos (call .expression ctx pos) := by
  let label : Alternative .module_specifier := ⟨"string", by decide⟩
  have hs : Doc.eval src.entry src.bytes call ctx pos ((stringLeaf label).form .normal) =
      markReply .module_specifier "string" pos (attributeText src ctx pos) := by
    change Doc.eval (owner := .module_specifier) src.entry src.bytes call ctx pos (.tag label
      (.mapWithContext (fun c t => Node.inContext c t.span .stringLiteral (stringFields t))
        (tok .stringLiteral))) = _
    rw [Doc.eval_tag, ite_eq_left (show enabled .module_specifier label ctx = true by rfl),
      Doc.eval_mapWithContext, eval_importToken (src := src) (by decide), importToken, attributeText]
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => rfl
    | ok t => by_cases h : t.kind = .stringLiteral <;> simp only [h, ↓reduceIte] <;> rfl
  rw [moduleSpecifier, Doc.eval_choice, hs, Doc.eval_tag,
    ite_eq_left (show enabled .module_specifier ⟨"expression", by decide⟩ ctx = true by rfl), Doc.eval_ref]
  rfl

theorem run_incremental_module_specifier (d : Nat) (on : extra .module_specifier = true) :
    Read.run (incremental extra) src (d + 1) .module_specifier ctx pos =
      moduleSpecifierReply src ctx pos (Read.run (incremental extra) src d .expression ctx pos) := by
  rw [Read.incremental_step (body := moduleSpecifier) on rfl (by decide), Read.eval]
  exact eval_moduleSpecifier (src := src) (call := Read.run (incremental extra) src d)

end Spec.TypeScript.Full
