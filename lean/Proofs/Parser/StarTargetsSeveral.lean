import Proofs.Parser.StarTargetsListSeq
import Proofs.Parser.StarExpressions
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def tupleSeqSeveralAlt : Spec.Peg Spec.Rule :=
  .seq [.ref .star_target, .plus (preAlt .Comma .star_target), .opt (.tok .Comma)]

def tupleSeqSeveralFn : ListFn := fun src s pos x => target.star_targets_several src s pos x

theorem tuple_seq_several_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat)
    (hact : ∀ q a items o, (Spec.grammar st).action (specSrc src) (specToks toks) .star_targets_tuple_seq pos.val q
      (.alt 0 (.seq [.val (.node a), .list items, .opt o])) = .nodes (a :: Spec.seconds items))
    (hfit : SeedsFit .star_target seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length) (hf : f ≤ y.val / 2)
    (hT : RuleSpec st toks src .star_target target.parse_star_target y) :
    AltSpecV st toks src seeds pos tupleSeqSeveralFn y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n tupleSeqSeveralAlt) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .star_targets_tuple_seq pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold tupleSeqSeveralFn
  unfold target.star_targets_several
  step with hT seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ .star_target _ _ hf _ g6) (Q := fun _ _ => True)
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
      exact exit_refV_err st _ _ _ _ _ _ hAA
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, exit_refV_none st _ _ _ _ _ _ hAA⟩
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      have hadv : pos.val < first.«end».val := by
        have hpl : pos.val ≤ (specToks toks).length := by
          simp only [specToks, List.length_map]
          exact Nat.le_of_lt hp
        exact specAns_adv st _ _ .star_target pos.val _ _ rfl hpl hsa
      obtain ⟨g31, g32, g33⟩ := g3
      step with first_item_content as ⟨q0, hq0, hq0i⟩
      obtain ⟨items0, e0⟩ := q0
      simp only [] at hq0 hq0i
      subst hq0
      unfold target.repeat_star_target
      step with tgt_loop_step st toks src seeds hr y f first.«end»
        (fun e he' => tok_then_alt st toks src seeds .Comma .star_target
          target.parse_star_target e y f
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) he hf
          (SeedsFit.later hfit (by scalar_tac)) hT) (toks.val.length - first.«end».val + 1) s1
        ⟨items0, first.«end»⟩ [] (by simp only []; scalar_tac) (Nat.le_refl _)
        (by unfold SeqOk; simp only [hq0i]; exact ⟨g32, by simp⟩) g4 g1 (by rw [g2.1]; exact hml) g5 g7 as
        ⟨r2, s2, b1, b2, b3⟩
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          subst_vars
          refine ⟨b1, g2.trans b2, trivial, trivial, trivial, ?_⟩
          cases e with
          | InvalidSyntax o =>
            exact lift_ref_ev st _ _ _ _ _ _ _ _ hev (plusR_error st src toks .Comma .star_target _ _ _ b3)
          | TooDeep o =>
            exact lift_ref st _ _ _ _ _ _ _ _ _ (Q := fun _ _ => True) (L := True) (r := core.result.Result.Err (error.ParseError.TooDeep o)) hev (plusR_none st src toks .Comma .star_target _ _ _ _ b3)
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ := b3
        simp only [] at c1 c2 c3 c6 c8
        simp only []
        split
        · rename_i heq
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
          have hids : ids = [] := by
            by_contra hne'
            have := c9 hne'
            scalar_tac
          have hacc : acc' = [] := (Collects.nil_iff c7).mp hids
          subst hacc
          refine ⟨b1, g2.trans b2, trivial, trivial, ⟨c4, c5⟩, ?_⟩
          exact lift_ref_ev st _ _ _ _ _ _ _ _ hev (plusR_fail st src toks .Comma .star_target _ _ _ _
            (by simpa using c8))
        · rename_i hne
          have hids : ids ≠ [] := by
            intro h
            have hacc : acc' = [] := (Collects.nil_iff c7).mp h
            subst hacc
            have := iterAns_nil_end st src toks .Comma .star_target _ _ (by simpa using c8)
            scalar_tac
          obtain ⟨a', rest, hacc⟩ : ∃ a' rest, acc' = a' :: rest := by
            cases acc' with
            | nil => exact absurd ((Collects.nil_iff c7).mpr rfl) hids
            | cons a rest => exact ⟨a, rest, rfl⟩
          subst hacc
          have hlt2 := c9 hids
          have hlen := iterAns_len _ _ _ _ _ _ c8
          have hcl := collects_length c7
          simp only [List.nil_append, List.length_nil, List.length_cons] at hlen hcl
          have hse0 : SolidEnd toks val1.«end».val := c3
          step with optional_comma s2 val1.«end» as ⟨e2, he2⟩
          obtain ⟨o1, o2, o3, o4⟩ := optional_comma_post toks s2 he b1.1 val1.«end» e2 hse0 c1.1 he2
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (some _)›
          obtain ⟨o5, o6, o7⟩ := o1
          have hv : val1.items.val = first.value :: ids := by simp [c6, hq0i]
          obtain ⟨o, hoe⟩ := opt_comma_ev st (specSrc src) (specToks toks)
            [.val (.node av), .list (a' :: rest)] val1.«end».val e2.val
            (by rcases o4 with h | ⟨h1, h2⟩
                · exact Or.inl h
                · exact Or.inr ⟨h1, by rw [h2]⟩)
          refine ⟨b1, g2.trans b2, ⟨by scalar_tac, by scalar_tac, Or.inl ?_, ?_⟩, ⟨o5, o6, fun hk => by
              simp [hk, Spec.isLayoutKind] at o7⟩, ⟨c4, c5⟩,
            .seq [.val (.node av), .list (a' :: rest), .opt o],
            lift_ref_ev st _ _ _ _ _ _ _ _ hev (plusR_ok st src toks .Comma .star_target _ _ _ _ _ _
              c8 hoe),
            av :: Spec.seconds (a' :: rest), ?_, ?_⟩
          · simp only [hv, List.length_cons]
            scalar_tac
          · intro id hid
            simp only [hv, List.mem_cons] at hid
            rcases hid with rfl | hid
            · exact Nat.lt_of_lt_of_le g33 (b2.2.1.length_le)
            · exact collects_lt c7 id hid
          · exact hact _ _ _ _
          · simp only [hv]
            exact meansAll_cons (hmv.grow b2.2) c7


def tupleSeqCommaAlt : Spec.Peg Spec.Rule := .seq [.ref .star_target, .tok .Comma]

def tupleSeqCommaFn : ListFn := fun src s pos x => target.star_targets_one_comma src s pos x

theorem tuple_seq_comma_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat)
    (hact : ∀ q a j, (Spec.grammar st).action (specSrc src) (specToks toks) .star_targets_tuple_seq pos.val q
      (.alt 1 (.seq [.val (.node a), .tok j])) = .nodes [a])
    (hfit : SeedsFit .star_target seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length) (hf : f ≤ y.val / 2)
    (hT : RuleSpec st toks src .star_target target.parse_star_target y) :
    AltSpecV st toks src seeds pos tupleSeqCommaFn y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n tupleSeqCommaAlt) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .star_targets_tuple_seq pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  unfold tupleSeqCommaFn
  unfold target.star_targets_one_comma
  step with hT seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ .star_target _ _ hf _ g6) (Q := fun _ _ => True)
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
      exact exit_refV_err st _ _ _ _ _ _ hAA
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, exit_refV_none st _ _ _ _ _ _ hAA⟩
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
        step as ⟨i, hi⟩
        step*
        subst_vars
        refine ⟨g1, g2, ⟨by scalar_tac, by scalar_tac, Or.inr (by simp [hv]), ?_⟩,
          ⟨by scalar_tac, by scalar_tac, ?_⟩, ⟨g5, g7⟩, .seq [.val (.node av), .tok first.«end».val],
          lift_ref_tok_ev st _ _ _ _ _ _ _ _ _ hev hk' (eventually_const (fun n => by rw [SQ_nil]; simp [hi])),
          [av], hact _ _ _, ?_⟩
        · intro id hid
          simp only [hv, List.mem_singleton] at hid
          subst hid
          exact g33
        · have : i.val - 1 = first.«end».val := by scalar_tac
          simp only [this, hkk]
          simp
        · simp only [hv]
          exact MeansAll.single hmv
      · rename_i hb
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lift_ref_no st _ _ _ _ _ _ _ _ _ hev
          (kindAt_of_not_at toks s1 first.«end».val .Comma ht1 (fun h => hb (hbb.mpr h)))⟩

end seedbed_python.parser
