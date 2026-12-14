import Proofs.Parser.Assign
import Proofs.Parser.PairLeaf
import Proofs.Parser.StarredExpression
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem kind_equal (k : token.TokenKind) :
    k.read_discriminant = token.TokenKind.Equal.read_discriminant ↔ k = .Equal := by
  cases k <;> simp [token.TokenKind.read_discriminant]

theorem keyword_means (l : View) (id operand : tree.NodeId) (arg : Option text.TextRange)
    (range : text.TextRange) (v : Spec.Node)
    (hid : id.val = l.nodes.length) (hv : Means l operand v) :
    Means (l.push ⟨.Keyword ⟨arg, operand⟩, range⟩) id
      (.keyword (arg.map specSpan) v (specSpan range)) := by
  obtain ⟨k, hk⟩ := hv
  refine ⟨k + 1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  rw [show meaning ⟨l.nodes ++ [⟨.Keyword ⟨arg, operand⟩, range⟩], l.lists, l.ops, l.olists, l.ids⟩ k operand = some v from
    meaning_le (View.Sub.push l _) k operand v hk]
  rfl

theorem named_keyword_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (R : Spec.Rule) (i : Nat) (pos y : Usize) (f : Nat)
    (hact : ∀ q v, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt i (.seq [.tok pos.val, .tok (pos.val + 1), .val (.node v)])) =
        .node (.keyword (some (Spec.tokSpan (specToks toks) pos.val)) v
          (Spec.extra (specToks toks) pos.val q)))
    (hfit : SeedsFit R seeds pos.val) (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hf : f ≤ y.val / 2) (hT : RuleSpec st toks src .expression expression.parse_expression y) :
    AltSpec st toks src seeds pos argument.named_keyword y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt2 .Name .Equal .expression)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold argument.named_keyword
  step with at_kind_spec s pos .Name kind_name as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val _ ht hlt hkk
    step as ⟨i, hi⟩
    step with at_kind_spec s i .Equal kind_equal as ⟨bb2, hbb2⟩
    split
    · rename_i hb2
      obtain ⟨hlt2, hkk2⟩ := hbb2.mp hb2
      have hk2' := kindAt_of_at toks s i.val _ ht hlt2 hkk2
      rw [hi] at hk2'
      step as ⟨i1, hi1⟩
      step with hT seeds s i1 he (SeedsFit.later hfit (by scalar_tac)) hg
        (by have h := next_lt_at he ht hlt2 hkk2 (by simp); scalar_tac) hml hm hms as ⟨r1, s1, h1⟩
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
      have hi1' : i1.val = pos.val + 2 := by scalar_tac
      rw [hi1'] at g6
      have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt2 .Name .Equal .expression)) =
          fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 2) .expression).bind
            (tailRes (fun tr => .seq [.tok pos.val, .tok (pos.val + 1), tr])) :=
        funext (fun n => preAlt2_yes st _ _ pos.val n .Name .Equal .expression hk' hk2')
      have hA := agree_tail (k := fun tr => .seq [.tok pos.val, .tok (pos.val + 1), tr]) (Q' := fun _ _ => True)
        (agree_of_agrees (agrees_fuel_le st _ _ .expression _ _ hf _ g6) (Q := fun _ _ => True) (fun _ _ _ => trivial))
        (fun _ _ _ => trivial)
      rw [← hF] at hA
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err err =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          subst_vars
          refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
          cases err <;> exact hA
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        cases val1 with
        | none =>
          simp only []
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, hA⟩
        | some operand =>
          simp only []
          have hlt3 : pos.val < operand.«end».val := by have := g3.1; scalar_tac
          have ht1 : s1.tokens = toks := g1.1
          step as ⟨tk, htk⟩
          step with finish_range toks s1 (.Keyword ⟨some tk.range, operand.value⟩) pos operand.«end» g1 hr hlt3 g3.2.1 as
            ⟨r2, s2, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
          · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
          · obtain ⟨v, hsa, hmv⟩ := g6
            obtain ⟨hs0, hs1, hs2⟩ := g4
            have htk' : tk = toks.val[pos.val] := by
              rw [htk]; simp [ht1]
            refine ⟨f1, g2.trans f2, ⟨by scalar_tac, g3.2.1, by rw [viewOf_nodes hn]; simp [hid]⟩,
              ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
              .seq [.tok pos.val, .tok (pos.val + 1), .val (.node v)], ?_,
              ⟨.keyword (some (Spec.tokSpan (specToks toks) pos.val)) v
                (Spec.extra (specToks toks) pos.val operand.«end».val), hact _ v, ?_⟩⟩
            · rw [hF]
              exact eventually_bind (ev_run hsa) (eventually_const (fun _ => rfl))
            · rw [extra_range toks pos.val operand.«end».val hpl hel hs0 hs2, hn,
                tokSpan_spec toks pos.val hp, htk']
              exact keyword_means (viewOf s1) _ _ (some (toks.val[pos.val]).range) _ v hid hmv
    · rename_i hb2
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      refine ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => preAlt2_no2 st _ _ pos.val n
        .Name .Equal .expression hk' ?_)⟩
      rw [← hi]
      exact kindAt_of_not_at toks s i.val _ ht (fun h => hb2 (hbb2.mpr h))
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => preAlt2_no1 st _ _ pos.val n
      .Name .Equal .expression (kindAt_of_not_at toks s pos.val _ ht (fun h => hb (hbb.mpr h))))⟩

end seedbed_python.parser
