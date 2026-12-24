import Spec.TypeScript.Full.AttributeEntryRun
import Spec.TypeScript.Full.ModuleAttributesEval

namespace Spec.TypeScript.Full

open Initial

def moduleSpecifierReply (src : Source) (ctx : Context) (pos : Nat)
    (expression : Reply Node) : Reply Node :=
  choiceReply (markReply .module_specifier "string" pos (attributeText src ctx pos))
    (markReply .module_specifier "expression" pos expression)

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_moduleSpecifier :
    eval src call ctx pos moduleSpecifier =
      moduleSpecifierReply src ctx pos (call .expression ctx pos) := by
  let label : Alternative .module_specifier := ⟨"string", by decide⟩
  have hs : eval src call ctx pos ((stringLeaf label).form .normal) =
      markReply .module_specifier "string" pos (attributeText src ctx pos) := by
    change eval (owner := .module_specifier) src call ctx pos (.tag label
      (.mapWithContext (fun c t => Node.inContext c t.span .stringLiteral (stringFields t))
        (tok .stringLiteral))) = _
    rw [eval_tag, ite_eq_left (show enabled .module_specifier label ctx = true by rfl),
      eval_mapWithContext, eval_importToken (by decide), importToken, attributeText]
    cases scan src pos .normal ctx.mode with
    | error => rfl
    | ok t => by_cases h : t.kind = .stringLiteral <;> simp only [h, ↓reduceIte] <;> rfl
  rw [moduleSpecifier, eval_choice, hs, eval_tag,
    ite_eq_left (show enabled .module_specifier ⟨"expression", by decide⟩ ctx = true by rfl), eval_ref]
  rfl

theorem run_incremental_module_specifier (d : Nat) (on : extra .module_specifier = true) :
    run (incremental extra) src (d + 1) .module_specifier ctx pos =
      moduleSpecifierReply src ctx pos (run (incremental extra) src d .expression ctx pos) := by
  rw [run, incremental_step (body := moduleSpecifier) on rfl]
  exact eval_moduleSpecifier (call := run (incremental extra) src d)

end Spec.TypeScript.Full
