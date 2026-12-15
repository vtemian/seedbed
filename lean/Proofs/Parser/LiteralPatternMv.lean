import Proofs.Parser.LiteralPatternBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem match_value_means (l : View) (id operand : tree.NodeId) (range : text.TextRange) (v : Spec.Node)
    (hid : id.val = l.nodes.length) (hv : Means l operand v) :
    Means (l.push ⟨.Pattern (.MatchValue operand), range⟩) id (.matchValue v (specSpan range)) := by
  obtain ⟨k, hk⟩ := hv
  refine ⟨k + 1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  rw [show meaning ⟨l.nodes ++ [⟨.Pattern (.MatchValue operand), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k operand
    = some v from meaning_le (View.Sub.push l _) k operand v hk]
  rfl

def orElseMv (g rest : RuleFn) : RuleFn := fun src s pos x => do
  let (r, s1) ← g src s pos x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => rest src s1 pos x
    | some hit => pattern.match_value s1 pos hit
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem orElseMv_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R : Spec.Rule) (i : Nat) (pos x : Usize) (g rest : RuleFn) (F0 Fr : Nat → Option (Spec.Res Spec.Value))
    (f : Nat) (T : Spec.Node → Spec.PTree Spec.Value) (hr : Room toks) (hm0 : Mono F0)
    (hact : ∀ q v, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q (.alt i (T v)) =
      .node (.matchValue v (Spec.extra (specToks toks) pos.val q)))
    (h0 : AltSpec st toks src seeds pos g x F0 f (QV pos T))
    (hrest : AltSpec st toks src seeds pos rest x Fr f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes t hit)) :
    AltSpec st toks src seeds pos (orElseMv g rest) x (fun n => (F0 n).bind (chooseNext i (Fr n))) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes t hit) := by
  intro s hg hml hm hms
  unfold orElseMv
  step with h0 s hg hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      exact agree_first (Q := fun t hit => ActQ st (specSrc src) (specToks toks) R pos.val (viewOf s1) t hit)
        (by cases e <;> exact g6) (by simp)
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step with hrest s1 g1 (by rw [g2.1]; exact hml) g5.1 g5.2 as ⟨r2, s2, h2⟩
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
      exact ⟨b1, g2.trans b2, b3, b4, b5, agree_next hm0 g6 b6⟩
    | some hit =>
      simp only []
      unfold pattern.match_value
      obtain ⟨t, hev, v, htv, hmv, hlt2⟩ := g6
      step with finish_range toks s1 (.Pattern (.MatchValue hit.value)) pos hit.«end» g1 hr hlt2 g3.2.1 as
        ⟨r2, s2, f1, f2, f3, f4⟩
      rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
      · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
      · obtain ⟨hs0, hs1, hs2⟩ := g4
        refine ⟨f1, g2.trans f2, ⟨by scalar_tac, g3.2.1, by rw [viewOf_nodes hn]; simp [hid]⟩,
          ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5.1 f2.2, by rw [f3]; exact g5.2⟩,
          .alt i t, eventually_bind hev (eventually_const (fun _ => rfl)),
          ⟨.matchValue v (Spec.extra (specToks toks) pos.val hit.«end».val), ?_, ?_⟩⟩
        · rw [htv]; exact hact _ v
        · rw [extra_range toks pos.val hit.«end».val hpl hel hs0 hs2, hn]
          exact match_value_means (viewOf s1) _ _ _ v hid hmv

end seedbed_python.parser
