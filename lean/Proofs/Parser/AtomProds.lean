import Proofs.Parser.AtomActions
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def nameProd : ProdFn := fun _ s pos => do
  let (r1, state1) ← action.add_name s tree.ExprContext.Load pos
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

def constProd (lit : tree.LiteralKind) : ProdFn := fun _ s pos => action.add_constant s lit pos

def numProd : ProdFn := fun src s pos => action.add_number src s pos

theorem name_means (l : View) (id : tree.NodeId) (range : text.TextRange) (ctx : tree.ExprContext)
    (hid : id.val = l.nodes.length) :
    Means (l.push ⟨.Expr (.Name range ctx), range⟩) id (.name ctx (specSpan range)) :=
  ⟨1, by simp [meaning, View.push, hid]⟩

theorem constant_means (l : View) (id : tree.NodeId) (lit : tree.Literal) (c : Spec.Constant)
    (hc : constantOf lit.kind = some c) (hid : id.val = l.nodes.length) :
    Means (l.push ⟨.Expr (.Constant lit none), lit.range⟩) id (.constant c (specSpan lit.range)) :=
  ⟨1, by simp [meaning, View.push, hid, hc]⟩

theorem name_prod (toks : alloc.vec.Vec token.Token) :
    ProdSpec toks (fun sp => .name .Load sp) nameProd := by
  intro hr src s pos hp hg
  have ht := hg.1
  unfold nameProd
  step with add_name_exact toks s .Load pos hg hr (by rw [ht]; exact hp) as ⟨r1, s1, h1, h2, h3, h4⟩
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

theorem push_constant_prod (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hr : Room toks) (hp : pos.val < toks.val.length) (lit : tree.Literal)
    (hlit : lit.range = (toks.val[pos.val]).range) (c : Spec.Constant) (hc : constantOf lit.kind = some c) :
    action.push_constant s lit pos ⦃ r s' =>
      ProdPost toks (fun sp => .constant c sp) pos hp s r s' ⦄ := by
  have ht := hg.1
  step with push_constant_exact toks s lit pos hg hr (by rw [ht]; exact hp) as ⟨r1, s1, h1, h2, h3, h4⟩
  rcases h4 with ⟨rfl, hbig⟩ | ⟨id, e, rfl, he, hid, hv⟩
  · exact ⟨h1, h2, h3, Or.inl ⟨rfl, hbig⟩⟩
  · refine ⟨h1, h2, h3, Or.inr ⟨id, e, rfl, he, ?_, ?_⟩⟩
    · rw [viewOf_nodes hv]
      simp [hid]
    · rw [hv, ← hlit]
      exact constant_means _ _ _ _ hc hid

theorem const_prod (toks : alloc.vec.Vec token.Token) (lit : tree.LiteralKind) (c : Spec.Constant)
    (hc : constantOf lit = some c) :
    ProdSpec toks (fun sp => .constant c sp) (constProd lit) := by
  intro hr src s pos hp hg
  have ht := hg.1
  unfold constProd action.add_constant
  step as ⟨i, hi⟩
  step with node_range_exact s pos i (by rw [ht]; exact hp) hi as ⟨rg, hrg⟩
  refine push_constant_prod toks s pos hg hr hp ⟨rg, lit⟩ ?_ c hc
  rw [hrg]
  simp only [ht]

theorem num_prod (toks : alloc.vec.Vec token.Token) :
    ProdSpec toks (fun sp => .constant .Number sp) numProd := by
  intro hr src s pos hp hg
  have ht := hg.1
  unfold numProd action.add_number
  step as ⟨i, hi⟩
  step with node_range_exact s pos i (by rw [ht]; exact hp) hi as ⟨rg, hrg⟩
  step with number_kind_ok src rg as ⟨kd, hkd⟩
  refine push_constant_prod toks s pos hg hr hp ⟨rg, kd⟩ ?_ .Number ?_
  · rw [hrg]
    simp only [ht]
  · rcases hkd with rfl | rfl | rfl <;> rfl

end seedbed_python.parser
