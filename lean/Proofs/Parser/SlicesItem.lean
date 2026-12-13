import Proofs.Parser.SliceLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem slice_or_starred_eq :
    expression.slice_or_starred = refChain (.slice, display.parse_slice)
      [(.starred_expression, argument.parse_starred_expression)] := by
  funext src s pos x
  unfold expression.slice_or_starred refChain orElse
  rfl

theorem item_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (_hfS : SeedsFit .slice seeds pos.val) (hfT : SeedsFit .starred_expression seeds pos.val)
    (hS : RuleSpec st toks src .slice display.parse_slice x)
    (hT : RuleSpec st toks src .starred_expression argument.parse_starred_expression x) :
    AltSpec st toks src seeds pos expression.slice_or_starred x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n elemS) f SepQS := by
  rw [slice_or_starred_eq]
  exact refChain_spec st toks src seeds pos x f hf he hp [(.starred_expression, argument.parse_starred_expression)]
    (.slice, display.parse_slice) 0
    (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> assumption)
    (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> assumption)

theorem gs_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks)
    (hfS : SeedsFit .slice seeds (pos.val + 1)) (hfT : SeedsFit .starred_expression seeds (pos.val + 1))
    (hS : RuleSpec st toks src .slice display.parse_slice y)
    (hT : RuleSpec st toks src .starred_expression argument.parse_starred_expression y) :
    AltSpec st toks src seeds pos (tokThen .Comma expression.slice_or_starred) y
      (fun n => GS st src toks n pos.val) f SepQS := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold tokThen
  step with at_kind_spec s pos .Comma (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Comma ht hlt hkk
    step as ⟨i1, hi1⟩
    have hnx : i1.val < toks.val.length := by rw [hi1]; exact next_lt_at he ht hlt hkk (by simp)
    step with item_alt st toks src seeds i1 y f hf he hnx (by rw [hi1]; exact hfS) (by rw [hi1]; exact hfT)
      hS hT s hg hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1
    have hF : (fun n => GS st src toks n pos.val) =
        fun n => cx st (specSrc src) (specToks toks) i1.val n elemS := by
      funext n
      rw [gs_yes st src toks n pos.val hk', hi1]
    rw [hF]
    exact ⟨g1, g2, g3.shift (by scalar_tac), g4, g5, g6⟩
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => gs_no st src toks n pos.val
      (kindAt_of_not_at toks s pos.val .Comma ht (fun h => hb (hbb.mpr h))))⟩

end seedbed_python.parser
