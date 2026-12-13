import Proofs.Parser.SeqCombinators
import Proofs.Parser.ListRepeat
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev tiItems : List (Spec.Peg Spec.Rule) :=
  [.ref .star_named_expression, .tok .Comma, .opt (.ref .star_named_expressions)]

theorem MeansAll.cons2 {l : View} {id : tree.NodeId} {ids : List tree.NodeId} {v : Spec.Node}
    {vs : List Spec.Node} (h1 : Means l id v) (h2 : MeansAll l ids vs) : MeansAll l (id :: ids) (v :: vs) := by
  obtain ⟨K1, a1⟩ := MeansAll.single h1
  obtain ⟨K2, a2⟩ := h2
  refine ⟨max K1 K2, fun K' hK' => ?_⟩
  have b1 := a1 K' (Nat.le_trans (Nat.le_max_left _ _) hK')
  have b2 := a2 K' (Nat.le_trans (Nat.le_max_right _ _) hK')
  simp only [List.mapM_cons, List.mapM_nil] at b1 ⊢
  simp only [b2]
  cases hm : meaning l K' id with
  | none => simp [hm] at b1
  | some x =>
    simp only [hm] at b1
    simp at b1
    simp [b1]

theorem seq_insert_in_front_content (first : tree.NodeId) (rest : Slice tree.NodeId)
    (h : rest.length + 1 ≤ Usize.max) :
    action.seq_insert_in_front first rest ⦃ v => v.val = first :: rest.val ⦄ := by
  unfold action.seq_insert_in_front
  step with singleton_seq_content first as ⟨v, hv⟩
  step with seq_extend_content v rest (by rw [hv]; simp only [List.length_singleton]; scalar_tac) as ⟨w, hw⟩
  simp [hw, hv]

def TIAgree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (q f : Nat) (nodes : View) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError → Prop
  | .Ok none => Eventually (fun n => SQ st (specSrc src) (specToks toks) n tiItems [] q) .fail
  | .Ok (some hit) => q < hit.«end».val ∧
      ((∃ y c, Eventually (fun n => SQ st (specSrc src) (specToks toks) n tiItems [] q)
          (.ok (.seq [.val (.node y), .tok c, .opt none]) hit.«end».val) ∧
          MeansAll nodes hit.value.val [y]) ∨
       (∃ y zs c, Eventually (fun n => SQ st (specSrc src) (specToks toks) n tiItems [] q)
          (.ok (.seq [.val (.node y), .tok c, .opt (some (.val (.nodes zs)))]) hit.«end».val) ∧
          MeansAll nodes hit.value.val (y :: zs)))
  | .Err e => Agree (fun n => SQ st (specSrc src) (specToks toks) n tiItems [] q) f (fun _ _ => True)
      nodes.Big (.Err e)

theorem tuple_items_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (hr : Room toks)
    (x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hS : RuleSpec st toks src .star_named_expression expression.parse_star_named_expression x)
    (hL : ListSpec st toks src .star_named_expressions expression.parse_star_named_expressions x)
    (seeds : Seeds) (s : Parser) (q : Usize) (he : EndsEof toks)
    (hfit : SeedsFit .star_named_expression seeds q.val) (hg : Good toks s) (hq : q.val < toks.val.length)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    expression.tuple_items src s q x ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
        MemoSolid toks s'.memo.val) ∧ TIAgree st toks src q.val f (viewOf s') r ⦄ := by
  unfold expression.tuple_items
  step with hS seeds s q he hfit hg hq hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨g1, g2, trivial, lcn_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
      exact ⟨g1, g2, ⟨g5, g7⟩, ev_ref_fail st _ _ .star_named_expression [.tok .Comma, .opt (.ref .star_named_expressions)]
        [] q.val (ev_run g6)⟩
    | some first =>
      simp only []
      obtain ⟨y, hsa, hmv⟩ := g6
      obtain ⟨g31, g32, g33⟩ := g3
      step with at_kind_spec s1 first.«end» .Comma
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
      split
      · rename_i hbb1
        obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
        have hk1' := kindAt_of_at toks s1 first.«end».val .Comma g1.1 hlt1 hk1
        have hnext := next_lt_at he g1.1 hlt1 hk1 (by simp)
        step as ⟨i, hi⟩
        have hi' : i.val = first.«end».val + 1 := hi
        step with hL seeds s1 i he (SeedsFit.later hfit (by scalar_tac)) g1 (by rw [hi']; exact hnext)
          (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, h2⟩
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h2
        rw [hi'] at c6
        step as ⟨cf1, hcf1⟩
        cases cf1 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err e =>
            simp only [unbranch] at hcf1
            subst hcf1
            step*
            obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
            refine ⟨c1, g2.trans c2, trivial, ?_⟩
            exact lift_ref_tok st _ _ .star_named_expression .Comma [.opt (.ref .star_named_expressions)] [] q.val
              first.«end».val (.val (.node y)) f (ev_run hsa) hk1'
              (lco_err st toks src _ _ _ _ hf _ _ _ _ c6)
        | Continue val1 =>
          simp only [unbranch] at hcf1
          subst hcf1
          cases val1 with
          | none =>
            simp only []
            step with singleton_seq_content first.value as ⟨v, hv⟩
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (some _)›
            refine ⟨c1, g2.trans c2, ⟨c5, c7⟩, by scalar_tac, Or.inl ⟨y, first.«end».val, ?_, ?_⟩⟩
            · simp only [hi']
              exact lift_ref_tok_ev st _ _ .star_named_expression .Comma [.opt (.ref .star_named_expressions)] []
                q.val first.«end».val (.val (.node y)) (ev_run hsa) hk1'
                (opt_ref_fail st _ _ .star_named_expressions [] ([] ++ [.val (.node y), .tok first.«end».val])
                  (first.«end».val + 1) (ev_run c6) (eventually_const (fun n => by simp [SQ_nil])))
            · simp only [hv]
              exact MeansAll.single (hmv.grow c2.2)
          | some rest =>
            simp only []
            obtain ⟨zs, hsa2, hmv2⟩ := c6
            obtain ⟨d1, d2, d3, d4⟩ := c3
            have hcap : (alloc.vec.Vec.deref rest.value).length + 1 ≤ Usize.max := by
              have : rest.value.val.length ≤ toks.val.length := by
                rcases d3 with h | h <;> scalar_tac
              have := hr.2
              simp only [vec_deref_length]
              scalar_tac
            step with seq_insert_in_front_content first.value (alloc.vec.Vec.deref rest.value) hcap as ⟨v, hv⟩
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (some _)›
            refine ⟨c1, g2.trans c2, ⟨c5, c7⟩, by scalar_tac, Or.inr ⟨y, zs, first.«end».val, ?_, ?_⟩⟩
            · exact lift_ref_tok_ev st _ _ .star_named_expression .Comma [.opt (.ref .star_named_expressions)] []
                q.val first.«end».val (.val (.node y)) (ev_run hsa) hk1'
                (opt_ref_ok st _ _ .star_named_expressions [] ([] ++ [.val (.node y), .tok first.«end».val])
                  (first.«end».val + 1) rest.«end».val (.val (.nodes zs)) (ev_run hsa2)
                  (eventually_const (fun n => by simp [SQ_nil])))
            · have hc := MeansAll.cons2 (hmv.grow c2.2) hmv2
              simpa [hv, alloc.vec.Vec.deref] using hc
      · rename_i hbb1
        have hk1' := kindAt_of_not_at toks s1 first.«end».val .Comma g1.1 (fun h => hbb1 (hb1.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
        exact ⟨g1, g2, ⟨g5, g7⟩, lift_ref_no st _ _ .star_named_expression .Comma
          [.opt (.ref .star_named_expressions)] [] q.val first.«end».val (.val (.node y)) (ev_run hsa) hk1'⟩

end seedbed_python.parser
