import Proofs.Parser.TypeAlias
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem ta_tail_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (s s1 : Parser) (pos i after x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .type_alias seeds pos.val) (he : EndsEof toks)
    (hi : i.val = pos.val + 1) (hpa : pos.val + 2 ≤ after.val) (hae : after.val ≤ toks.val.length)
    (hp : pos.val < toks.val.length)
    (hE : RuleSpec st toks src .expression expression.parse_expression x)
    (params : alloc.vec.Vec tree.NodeId) (pvs : List Spec.Node) (optT : Spec.PTree Spec.Value)
    (hact : ∀ q e ev, (Spec.grammar st).action (specSrc src) (specToks toks) .type_alias pos.val q
      (.alt 0 (.seq [.tok pos.val, .tok i.val, optT, .tok e, .val (.node ev)])) =
        .node (.typeAlias (.name .Store (Spec.tokSpan (specToks toks) i.val)) pvs ev
          (Spec.extra (specToks toks) pos.val q)))
    (g1 : Good toks s1) (g2 : Grow s s1)
    (hml : s1.memo.val.length = toks.val.length)
    (hmem : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val)
    (hmv : MeansAll (viewOf s1) params.val pvs) :
    taRest src s1 params after i pos x ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n [.tok .Equal, .ref .expression]
        [.tok pos.val, .tok i.val, optT] after.val) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .type_alias pos.val nodes (.alt 0 t) hit)
      s r s' ⦄ := by
  have ht := g1.1
  unfold taRest
  step with at_kind_spec s1 after .Equal (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨b2, hb2⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hb2.mp hb
    have hk' := kindAt_of_at toks s1 after.val .Equal ht hlt hkk
    have hnx := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i2, hi2⟩
    step with hE seeds s1 i2 he (SeedsFit.later hfit (by rw [hi2]; scalar_tac)) g1
      (by rw [hi2]; exact hnx) hml hmem hms as ⟨r2, s2, h2⟩
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h2
    rw [hi2] at c6
    have hA := agree_of_agrees (agrees_fuel_le st _ _ .expression _ _ hf _ c6) (Q := fun _ _ => True)
      (fun _ _ _ => trivial)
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
        refine ⟨c1, g2.trans c2, trivial, trivial, trivial, ?_⟩
        exact lift_tok st _ _ _ _ _ _ _ hk' (exit_ref st _ _ _ _ _ _ hA (by simp [resErr]))
    | Continue val2 =>
      simp only [unbranch] at hcf2
      subst hcf2
      cases val2 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩,
          lift_tok st _ _ _ _ _ _ _ hk' (exit_ref st _ _ _ _ _ _ hA (by simp))⟩
      | some value =>
        simp only []
        obtain ⟨ev, hsa, hmv2⟩ := c6
        have hev := ev_run hsa
        obtain ⟨hs0, hs1, hs2⟩ := c4
        obtain ⟨k31, k32, k33⟩ := c3
        unfold taTail
        have hit : i.val < s2.tokens.val.length := by
          have := c1.1
          rw [this]
          scalar_tac
        step with store_name_exact toks s2 i c1 hr hit as ⟨r3, s3, n1, n2, n3, n4⟩
        step as ⟨cf3, hcf3⟩
        cases cf3 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err e =>
            simp only [unbranch] at hcf3
            subst hcf3
            step*
            rcases n4 with ⟨hh, hbig⟩ | ⟨id, hid0, _⟩
            · injection hh with he'
              subst he'
              obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
              exact ⟨n1, g2.trans (c2.trans n2), trivial, trivial, trivial, hbig⟩
            · cases hid0
        | Continue val3 =>
          simp only [unbranch] at hcf3
          subst hcf3
          rcases n4 with ⟨hh, _⟩ | ⟨nid, hnid, hnid0, hv3⟩
          · cases hh
          · cases hnid
            step with add_list_content toks s3 (alloc.vec.Vec.deref params) n1 hr as
              ⟨r4, s4, a1, a2, a3, a4, a5⟩
            step as ⟨cf4, hcf4⟩
            cases cf4 with
            | Break residual =>
              cases residual with
              | Ok y => exact nomatch y
              | Err e =>
                simp only [unbranch] at hcf4
                subst hcf4
                step*
                obtain ⟨he', hbig⟩ := a4 e rfl
                subst he'
                obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
                exact ⟨a1, g2.trans (c2.trans (n2.trans a2)), trivial, trivial, trivial, hbig⟩
            | Continue val4 =>
              simp only [unbranch] at hcf4
              subst hcf4
              obtain ⟨e2, st2, ln2⟩ := a5 val4 rfl
              have hlt2 : pos.val < value.«end».val := by have := k31; scalar_tac
              step with finish_range toks s4 (.Stmt (.TypeAlias val3 val4 value.value)) pos value.«end» a1 hr
                hlt2 k32 as ⟨r5, s5, f1, f2, f3, f4⟩
              rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
              · exact ⟨f1, g2.trans (c2.trans (n2.trans (a2.trans f2))), trivial, trivial, trivial, hlen⟩
              · have hsub : (viewOf s2).Sub (viewOf s4) := n2.2.trans a2.2
                have hsub1 : (viewOf s1).Sub (viewOf s4) := c2.2.trans hsub
                refine ⟨f1, g2.trans (c2.trans (n2.trans (a2.trans f2))),
                  ⟨by scalar_tac, k32, by rw [viewOf_nodes hn]; simp [hid]⟩, ⟨hs0, hs1, hs2⟩,
                  ⟨by rw [f3, a3, n3]; exact MemoCorrect.grow c5 (hsub.trans f2.2),
                    by rw [f3, a3, n3]; exact c7⟩,
                  .seq [.tok pos.val, .tok i.val, optT, .tok after.val, .val (.node ev)], ?_,
                  ⟨.typeAlias (.name .Store (Spec.tokSpan (specToks toks) i.val)) pvs ev
                    (Spec.extra (specToks toks) pos.val value.«end».val), hact _ _ _, ?_⟩⟩
                · refine lift_tok_ev st _ _ _ _ _ _ hk' ?_
                  refine lift_ref_ev st _ _ _ _ _ _ _ _ hev ?_
                  exact eventually_const (fun n => by simp [SQ_nil])
                · rw [extra_range toks pos.val value.«end».val hp hs1 hs0 hs2, hn]
                  have hnm : (viewOf s4).nodes[val3.val]? = some ⟨.Expr (.Name (s2.tokens.val[i.val]).range .Store),
                      (s2.tokens.val[i.val]).range⟩ := by
                    rw [e2, hv3]
                    simp [View.push, hnid0, viewOf, treeView]
                  have hrg : (s2.tokens.val[i.val]).range = (toks.val[i.val]'(by scalar_tac)).range := by
                    have := c1.1
                    simp only [this]
                  rw [hrg] at hnm
                  have hsl : slice (viewOf s4).lists val4.start.val val4.len.val = some params.val := by
                    rw [e2]
                    simp only [st2, ln2, vec_deref_length]
                    have := slice_append (viewOf s3).lists params.val
                    simpa [e2, st2, ln2, alloc.vec.Vec.deref] using this
                  have := type_alias_means (viewOf s4) val3 id value.value (toks.val[i.val]'(by scalar_tac)).range
                    ⟨(toks.val[pos.val]'hp).range.start, (toks.val[value.«end».val - 1]'hs1).range.«end»⟩ val4 params.val pvs ev
                    (by simpa [viewOf, treeView] using hid) hnm hsl (hmv.grow hsub1) (hmv2.grow hsub)
                  rw [tokSpan_spec toks i.val (by scalar_tac)]
                  exact this
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    have hk' := kindAt_of_not_at toks s1 after.val .Equal ht (fun h => hb (hb2.mpr h))
    exact ⟨g1, g2, trivial, trivial, ⟨hmem, hms⟩, eventually_const (fun n => by
      simp [SQ_tok, hk'])⟩

end seedbed_python.parser
