import Proofs.Parser.StarTargetsTupleSeq
import Proofs.Parser.StarAtomTuple
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem sq_star_pre (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (k : token.TokenKind) (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule)) (n : Nat)
    (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st (specSrc src) (specToks toks) n (.star (preAlt k N) :: rest) acc q =
      (Spec.iterate (StepF st src toks k N n) (toks.val.length + 1) q []).bind
        (plusKR st (specSrc src) (specToks toks) n rest acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, hl]
  congr 1
  funext res
  cases res <;> simp [plusKR, SQ, Spec.Peg.isCut]

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
  (k : token.TokenKind) (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
  (acc : List (Spec.PTree Spec.Value))

theorem starP_ok (q e : Nat) (L : List (Spec.PTree Spec.Value)) {x : Spec.Res Spec.Value}
    (h : IterAns (StepF st src toks k N) toks.val.length [] q (.ok (.list L) e))
    (hr : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list L]) e) x) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.star (preAlt k N) :: rest) acc q) x := by
  obtain ⟨n₀, hn⟩ := h
  obtain ⟨m₀, hm⟩ := hr
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_star_pre, hn n (toks.val.length + 1) (by scalar_tac) (by scalar_tac)]
  simp only [Option.bind_some, plusKR]
  exact hm n (by scalar_tac)

theorem starP_error (q : Nat) (h : IterAns (StepF st src toks k N) toks.val.length [] q .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.star (preAlt k N) :: rest) acc q) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_star_pre, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [plusKR]

theorem starP_none (q f : Nat) (h : IterNone (StepF st src toks k N) f [] q) :
    SQ st (specSrc src) (specToks toks) f (.star (preAlt k N) :: rest) acc q = none := by
  rw [sq_star_pre, h (toks.val.length + 1)]
  rfl

end

def starTargetsTupleAlt : Spec.Peg Spec.Rule :=
  .seq [.ref .star_target, .star (preAlt .Comma .star_target), .opt (.tok .Comma)]

def starTargetsTupleFn : RuleFn := fun src s pos x => target.star_targets_tuple src s pos x

theorem star_targets_tuple_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat)
    (hact : ∀ q a items o, (Spec.grammar st).action (specSrc src) (specToks toks) .star_targets pos.val q
      (.alt 1 (.seq [.val (.node a), .list items, .opt o])) =
        .node (.tuple (a :: Spec.seconds items) .Store (Spec.extra (specToks toks) pos.val q)))
    (hfit : SeedsFit .star_target seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length) (hf : f ≤ y.val / 2)
    (hT : RuleSpec st toks src .star_target target.parse_star_target y) :
    AltSpec st toks src seeds pos starTargetsTupleFn y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n starTargetsTupleAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .star_targets pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  unfold starTargetsTupleFn
  unfold target.star_targets_tuple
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
            exact lift_ref st _ _ _ _ _ _ _ _ _ hev (starP_error st src toks .Comma .star_target _ _ _ b3)
          | TooDeep o =>
            exact lift_ref st _ _ _ _ _ _ _ _ _ hev (starP_none st src toks .Comma .star_target _ _ _ _ b3)
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ := b3
        simp only [] at c1 c2 c3 c6 c8
        simp only []
        have hse0 : SolidEnd toks val1.«end».val := c3
        step with optional_comma s2 val1.«end» as ⟨e2, he2⟩
        obtain ⟨o1, o2, o3, o4⟩ := optional_comma_post toks s2 he b1.1 val1.«end» e2 hse0 c1.1 he2
        step with add_list_content toks s2 (alloc.vec.Vec.deref val1.items) b1 hr as ⟨r3, s3, d1, d2, dm, de, dc⟩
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
            exact ⟨d1, g2.trans (b2.trans d2), trivial, trivial, trivial, hbig⟩
        | Continue nl =>
          simp only [unbranch] at hcf2
          subst hcf2
          simp only []
          obtain ⟨hv3, hs3, hl3⟩ := dc nl rfl
          have hlt3 : pos.val < e2.val := by scalar_tac
          step with finish_range toks s3 (.Expr (.Tuple nl .Store)) pos e2 d1 hr hlt3 o2 as
            ⟨r4, s4, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
          · exact ⟨f1, g2.trans (b2.trans (d2.trans f2)), trivial, trivial, trivial, hlen⟩
          · obtain ⟨hs0, hs1, hs2⟩ := o1
            have hsub : (viewOf s2).Sub (viewOf s4) := d2.2.trans f2.2
            have hL : (alloc.vec.Vec.deref val1.items).val = first.value :: ids := by
              simp [alloc.vec.Vec.deref, c6, hq0i]
            obtain ⟨K, hK⟩ := Collects.mapM_cons (hmv.grow (b2.2.trans d2.2)) (c7.grow d2.2)
            obtain ⟨o, hoe⟩ := opt_comma_ev st (specSrc src) (specToks toks)
              [.val (.node av), .list acc'] val1.«end».val e2.val
              (by rcases o4 with h | ⟨h1, h2⟩
                  · exact Or.inl h
                  · exact Or.inr ⟨h1, by rw [h2]⟩)
            refine ⟨f1, g2.trans (b2.trans (d2.trans f2)), ⟨by scalar_tac, o2, by
              rw [viewOf_nodes hn]; simp [hid]⟩, ⟨hs0, hs1, hs2⟩,
              ⟨by rw [f3, dm]; exact MemoCorrect.grow c4 hsub, by rw [f3, dm]; exact c5⟩,
              .seq [.val (.node av), .list acc', .opt o],
              lift_ref_ev st _ _ _ _ _ _ _ _ hev (starP_ok st src toks .Comma .star_target _ _ _ _ _
                c8 hoe),
              ⟨.tuple (av :: Spec.seconds acc') .Store
                (Spec.extra (specToks toks) pos.val e2.val), hact _ _ _ _, ?_⟩⟩
            rw [extra_range toks pos.val e2.val hpl hel hs0 hs2, hn]
            refine starTgtTuple_means (viewOf s3) id nl _ _ _ K hid ?_ hK
            have hlists : (viewOf s3).lists = (viewOf s2).lists ++ ↑val1.items.deref := by rw [hv3]
            rw [hlists, hs3, hl3, hL]
            exact slice_append _ _

end seedbed_python.parser
