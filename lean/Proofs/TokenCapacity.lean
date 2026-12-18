import Aeneas
import SeedbedPython.Funs
open Aeneas Aeneas.Std Result

namespace seedbed_python.lexer

theorem token_capacity_spec (len : Usize) :
    token_capacity len ⦃ r => r.val ≤ 65536 ⦄ := by
  unfold token_capacity
  step
  split <;> simp only [WP.spec_ok] <;> scalar_tac

end seedbed_python.lexer
