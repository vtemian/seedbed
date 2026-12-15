import Proofs.Parser.PatCaptureInv
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem kindAt_to_at (toks : alloc.vec.Vec token.Token) (s : Parser) (i : Nat) (k : token.TokenKind)
    (ht : s.tokens = toks) (h : Spec.kindAt (specToks toks) i = some k) :
    ∃ hlt : i < s.tokens.val.length, (s.tokens.val[i]).kind = k := by
  rw [kindAt_specToks] at h
  obtain ⟨t, h1, h2⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp h1
  subst ht
  exact ⟨hlt, by rw [hget]; exact h2⟩

theorem stop_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (i : Usize) (hg : Good toks s) :
    pattern.followed_by_pattern_stop s i ⦃ b => b = true ↔ StopAt (specToks toks) i.val ⦄ := by
  have ht := hg.1
  unfold pattern.followed_by_pattern_stop
  step with at_kind_spec s i .Dot (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨b1, hb1⟩
  split
  · rename_i h
    simp only [WP.spec_ok]
    obtain ⟨hlt, hk⟩ := hb1.mp h
    have := kindAt_of_at toks s i.val .Dot ht hlt hk
    simp [StopAt, this]
  · rename_i h
    have n1 := kindAt_of_not_at toks s i.val .Dot ht (fun h' => h (hb1.mpr h'))
    step with at_kind_spec s i .Lpar (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      as ⟨b2, hb2⟩
    split
    · rename_i h2
      simp only [WP.spec_ok]
      obtain ⟨hlt, hk⟩ := hb2.mp h2
      have := kindAt_of_at toks s i.val .Lpar ht hlt hk
      simp [StopAt, this]
    · rename_i h2
      have n2 := kindAt_of_not_at toks s i.val .Lpar ht (fun h' => h2 (hb2.mpr h'))
      step with at_kind_spec s i .Equal (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        as ⟨b3, hb3⟩
      constructor
      · intro h3
        obtain ⟨hlt, hk⟩ := hb3.mp h3
        have := kindAt_of_at toks s i.val .Equal ht hlt hk
        simp [StopAt, this]
      · intro hs
        apply hb3.mpr
        rcases hs with h | h | h
        · exact absurd h n1
        · exact absurd h n2
        · exact kindAt_to_at toks s i.val .Equal ht h

def ptTail (s : Parser) (pos i : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let (r1, state1) ← action.store_name s pos
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r2 ← parser.matched val i
    ok (r2, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem pt_tail_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s : Parser) (pos i : Usize)
    (hg : Good toks s) (hp : pos.val < toks.val.length) (hi : i.val = pos.val + 1) :
    ptTail s pos i ⦃ r s' => ProdPost toks (fun sp => .name .Store sp) pos hp s r s' ⦄ := by
  have ht := hg.1
  unfold ptTail
  step with store_name_exact toks s pos hg hr (by rw [ht]; exact hp) as ⟨r1, s1, h1, h2, h3, h4⟩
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
      refine ⟨h1, h2, h3, Or.inr ⟨id, i, ‹_›, hi, ?_, ?_⟩⟩
      · rw [viewOf_nodes hv]
        simp [hid]
      · rw [hv, hrng]
        exact name_means _ _ _ _ hid

def ptBody : RuleFn := fun source state pos _ => do
  let s ← lift (Array.to_slice (Array.make 1#usize [ 95#u8 ]))
  let b ← parser.at_soft_keyword source state pos s
  if b then
    let r1 ← no_match tree.NodeId
    ok (r1, state)
  else
    let b1 ← parser.«at» state pos token.TokenKind.Name
    if b1 then
      let i ← pos + 1#usize
      let b2 ← pattern.followed_by_pattern_stop state i
      if b2 then
        let r1 ← no_match tree.NodeId
        ok (r1, state)
      else ptTail state pos i
    else
      let r1 ← no_match tree.NodeId
      ok (r1, state)

theorem parse_pattern_capture_target_eq : pattern.parse_pattern_capture_target = viaDescend ptBody := by
  funext src s pos x
  unfold pattern.parse_pattern_capture_target viaDescend ptBody ptTail
  rfl

end seedbed_python.parser
