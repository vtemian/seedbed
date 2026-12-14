import Proofs.Parser.DelTAtomList
import Proofs.Parser.DelTAtomTuple
import Proofs.Parser.AtomProds
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def nameCtxProd (ctx : tree.ExprContext) : ProdFn := fun _ s pos => do
  let (r1, state1) ← action.add_name s ctx pos
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    let i ← pos + 1#usize
    let r2 ← parser.matched val1 i
    ok (r2, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem name_ctx_prod (ctx : tree.ExprContext) (toks : alloc.vec.Vec token.Token) :
    ProdSpec toks (fun sp => .name ctx sp) (nameCtxProd ctx) := by
  intro hr src s pos hp hg
  have ht := hg.1
  unfold nameCtxProd
  step with add_name_exact toks s ctx pos hg hr (by rw [ht]; exact hp) as ⟨r1, s1, h1, h2, h3, h4⟩
  have hrng : (s.tokens.val[pos.val]'(by rw [ht]; exact hp)).range = (toks.val[pos.val]).range := by
    simp only [ht]
  rcases h4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hv⟩
  · step as ⟨cf, hcf⟩
    simp only [unbranch] at hcf
    cases cf with
    | Continue v => cases hcf
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [core.result.Result.Err.injEq] at hcf
        subst hcf
        step*
        subst_vars
        exact ⟨h1, h2, h3, Or.inl ⟨rfl, hbig⟩⟩
  · step as ⟨cf, hcf⟩
    simp only [unbranch] at hcf
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e => cases hcf
    | Continue val =>
      simp only [core.result.Result.Ok.injEq] at hcf
      subst hcf
      step*
      refine ⟨h1, h2, h3, Or.inr ⟨id, _, ‹_›, by scalar_tac, ?_, ?_⟩⟩
      · rw [viewOf_nodes hv]
        simp [hid]
      · rw [hv, hrng]
        exact name_means _ _ _ _ hid

end seedbed_python.parser
