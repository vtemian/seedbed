import Spec.TypeScript.Full.ReadCombinators
import Spec.TypeScript.Separated

namespace Spec.TypeScript.Initial.Doc

variable {Out : Rule → Type} {r : Rule} {α : Type} {entry : Option Nat}
  {src : Source} {call : Call Out} {ctx : Context} {pos stop : Nat} {tr : Derivation}
  {item : Form Out r α} {allowTrailing allowEmpty : Bool}

theorem eval_commaItems :
    eval entry src call ctx pos (.commaItems item allowEmpty allowTrailing) =
      commaReply pos allowEmpty (eval entry src call ctx pos (.separated1 item (tok .comma) allowTrailing)) := by
  cases allowEmpty <;>
    simp only [Form.commaItems, tok, Bool.false_eq_true, ↓reduceIte, eval_opt, eval]
  all_goals
    cases eval entry src call ctx pos (.separated1 item (.tok .normal .comma) allowTrailing) with
    | fail reason => cases reason <;> rfl
    | hit => simp [optReply, commaReply, Derivation.append]

theorem commaItems_span {items : Items α}
    (h : eval entry src call ctx pos (.commaItems item allowEmpty allowTrailing) = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ ∧ (items.values = [] →
      allowEmpty = true ∧ stop = pos ∧ items.trailingComma = false ∧ tr = {}) := by
  rw [eval_commaItems] at h
  generalize eval entry src call ctx pos (.separated1 item (tok .comma) allowTrailing) = result at h
  cases result with
  | fail reason => cases reason <;> cases allowEmpty <;> cases h <;> simp
  | hit => cases h; simp [Separated.values]

end Spec.TypeScript.Initial.Doc
