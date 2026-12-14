import Proofs.Parser.StarExpressions
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def starSingleAlt : Spec.Peg Spec.Rule := .seq [.ref .star_expression, .tok .Comma]

def singleFn : RuleFn := fun src s pos x => expression.star_expressions_single src s pos x

theorem singleton_seq_content (node : tree.NodeId) :
    action.singleton_seq node ⦃ v => v.val = [node] ⦄ := by
  unfold action.singleton_seq
  step*

theorem star_single_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat)
    (hact : ∀ q a j, (Spec.grammar st).action (specSrc src) (specToks toks) .star_expressions pos.val q
      (.alt 1 (.seq [.val (.node a), .tok j])) =
        .node (.tuple [a] .Load (Spec.extra (specToks toks) pos.val q)))
    (hfit : SeedsFit .star_expression seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length) (hf : f ≤ y.val / 2)
    (hT : RuleSpec st toks src .star_expression expression.parse_star_expression y) :
    AltSpec st toks src seeds pos singleFn y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n starSingleAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .star_expressions pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  unfold singleFn
  unfold expression.star_expressions_single
  step with hT seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ .star_expression _ _ hf _ g6) (Q := fun _ _ => True)
    (fun _ _ _ => trivial)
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
      cases e <;> exact exit_ref st _ _ _ _ _ _ hAA (by simp [resErr])
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, exit_ref st _ _ _ _ _ _ hAA (by simp)⟩
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      obtain ⟨g31, g32, g33⟩ := g3
      have ht1 := g1.1
      step with at_kind_spec s1 first.«end» .Comma
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        have hk' := kindAt_of_at toks s1 first.«end».val .Comma ht1 hlt hkk
        have hnx := next_lt_at he ht1 hlt hkk (by simp)
        step with singleton_seq_content first.value as ⟨v, hv⟩
        step with add_list_content toks s1 (alloc.vec.Vec.deref v) g1 hr as ⟨r3, s3, d1, d2, dm, de, dc⟩
        step as ⟨cf2, hcf2⟩
        cases cf2 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err e =>
            simp only [unbranch] at hcf2
            subst hcf2
            step*
            subst_vars
            obtain ⟨rfl, hbig⟩ := de _ rfl
            exact ⟨d1, g2.trans d2, trivial, trivial, trivial, hbig⟩
        | Continue nl =>
          simp only [unbranch] at hcf2
          subst hcf2
          simp only []
          obtain ⟨hv3, hs3, hl3⟩ := dc nl rfl
          step as ⟨i, hi⟩
          have hlt3 : pos.val < i.val := by scalar_tac
          step with finish_range toks s3 (.Expr (.Tuple nl .Load)) pos i d1 hr hlt3 (by scalar_tac) as
            ⟨r4, s4, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
          · exact ⟨f1, g2.trans (d2.trans f2), trivial, trivial, trivial, hlen⟩
          · have hsub : (viewOf s1).Sub (viewOf s4) := d2.2.trans f2.2
            have hL : (alloc.vec.Vec.deref v).val = [first.value] := by simp [alloc.vec.Vec.deref, hv]
            have hidx : i.val - 1 = first.«end».val := by scalar_tac
            obtain ⟨K, hK⟩ := hmv.grow d2.2
            have hs2 : Spec.isLayoutKind (toks.val[i.val - 1]).kind = false := by
              have ht1' := ht1
              subst ht1'
              simp only [hidx, hkk, Spec.isLayoutKind]
            refine ⟨f1, g2.trans (d2.trans f2), ⟨by scalar_tac, by scalar_tac, by
              rw [viewOf_nodes hn]; simp [hid]⟩, ⟨by scalar_tac, by scalar_tac, hs2⟩,
              ⟨by rw [f3, dm]; exact MemoCorrect.grow g5 hsub, by rw [f3, dm]; exact g7⟩,
              .seq [.val (.node av), .tok first.«end».val],
              lift_ref_tok_ev st _ _ _ _ _ _ _ _ _ hev hk' (eventually_const (fun n => by rw [SQ_nil]; simp [hi])),
              ⟨.tuple [av] .Load (Spec.extra (specToks toks) pos.val i.val), hact _ _ _, ?_⟩⟩
            rw [extra_range toks pos.val i.val hpl hel (by scalar_tac) hs2, hn]
            refine tuple_means (viewOf s3) id nl [first.value] _ _ K hid ?_ ?_
            · have hlists : (viewOf s3).lists = (viewOf s1).lists ++ ↑(alloc.vec.Vec.deref v) := by rw [hv3]
              rw [hlists, hs3, hl3, hL]
              exact slice_append _ _
            · simp only [List.mapM_cons, List.mapM_nil, hK]
              rfl
      · rename_i hb
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lift_ref_no st _ _ _ _ _ _ _ _ _ hev
          (kindAt_of_not_at toks s1 first.«end».val .Comma ht1 (fun h => hb (hbb.mpr h)))⟩

end seedbed_python.parser
