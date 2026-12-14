import Proofs.Parser.AssignmentChain
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem assign_fit_ge {seeds : Seeds} {pos e : Nat} (N : Spec.Rule) (hr : rank N < rank Spec.Rule.assignment)
    (h : SeedsFit Spec.Rule.assignment seeds pos) (he : pos ≤ e) : SeedsFit N seeds e := by
  rcases Nat.eq_or_lt_of_le he with rfl | hlt
  · exact h.lower hr
  · exact h.later hlt

abbrev chainItems : List (Spec.Peg Spec.Rule) :=
  [.plus assignItem, .ref .annotated_rhs, .notAhead (.tok .Equal), .opt Spec.Peg.never]

theorem chained_assignment_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit Spec.Rule.assignment seeds pos.val) (he : EndsEof toks)
    (hpl : pos.val < toks.val.length)
    (hS : RuleSpec st toks src Spec.Rule.star_targets target.parse_star_targets y)
    (hA : RuleSpec st toks src Spec.Rule.annotated_rhs statement.parse_annotated_rhs y) :
    AltSpec st toks src seeds pos statement.chained_assignment y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n annAlt2) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes (.alt 2 t) hit) := by
  rw [chained_assignment_eq]
  intro s hg hml hm hms
  have hF2 : (fun n => cx st (specSrc src) (specToks toks) pos.val n annAlt2) = fun n =>
      SQ st (specSrc src) (specToks toks) n chainItems [] pos.val := funext (fun n => rfl)
  rw [hF2]
  unfold chainBody
  unfold statement.repeat_assigned_target
  step with repeat_target_loop_step st toks src seeds hr he y f pos hf
    (fun e he' => assign_fit_ge _ (by decide) hfit he') hS (toks.val.length - pos.val + 1) s
    ⟨alloc.vec.Vec.new tree.NodeId, pos⟩ [] (by simp only []; scalar_tac) (Nat.le_refl _) hpl
    (by unfold SeqOk; simp [alloc.vec.Vec.new]; scalar_tac) hg hml hm hms as ⟨r1, s1, b1, b2, b3⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y' => exact nomatch y'
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      refine ⟨b1, b2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o => exact plusT_error st src toks _ [] pos.val b3
      | TooDeep o => exact plusT_none st src toks _ [] pos.val f b3
      | TooLarge => exact b3
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    simp only []
    obtain ⟨c1, c2, c3, c4, ids, acc', c6, c9, c7, c8, c10⟩ := b3
    simp only [] at c1 c2 c3 c4 c6 c9 c7 c8 c10
    unfold chainAfter
    split
    · rename_i heq
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      have hids : ids = [] := by
        by_contra hne
        have := (c7 hne).1
        have h2 : val.«end».val = pos.val := by rw [heq]
        scalar_tac
      have hacc : acc' = [] := (c8.nil_iff).mp hids
      refine ⟨b1, b2, trivial, trivial, ⟨c3, c4⟩, ?_⟩
      subst hacc
      exact plusT_fail st src toks _ [] pos.val val.«end».val c10
    · rename_i hne
      have hids : ids ≠ [] := fun h => hne (by have := c9 h; scalar_tac)
      obtain ⟨hlt, hsol, hlen⟩ := c7 hids
      obtain ⟨a, rs, ha⟩ : ∃ a rs, acc' = a :: rs := by
        cases hh : acc' with
        | nil => exact absurd ((c8.nil_iff).mpr hh) hids
        | cons a rs => exact ⟨a, rs, rfl⟩
      subst ha
      have hitems : val.items.val = ids := by rw [c6]; rfl
      refine WP.spec_mono (refK_spec st toks src seeds .annotated_rhs statement.parse_annotated_rhs pos
        val.«end» y f hf he hlen (SeedsFit.later hfit hlt) hA
        (fun n => kont st (specSrc src) (specToks toks) n [.notAhead (.tok .Equal), .opt Spec.Peg.never]
          [.list (a :: rs)])
        (fun _ => rfl) (fun _ => rfl)
        (fun nodes t hit' => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes (.alt 2 t) hit')
        (chainTail pos val.items) s1 b1 (by rw [b2.1]; exact hml) c3 c4 ?_) ?_
      · intro s2 value vv hgr hg2 hml2 hm2 hms2 hmv hho hsolv
        exact chain_tail_spec st toks src seeds hr pos f val.items ids (a :: rs) value vv s2 hg2 hml2 hm2 hms2
          hitems (c8.grow hgr.2) hmv (Nat.lt_of_lt_of_le hlt hho.1) hho.2.1 hsolv
      · rintro ⟨r, s'⟩ ⟨a1, a2, a3, a4, a5, a6⟩
        refine ⟨a1, b2.trans a2, a3, a4, a5, ?_⟩
        refine plusT_agree st src toks [.ref .annotated_rhs, .notAhead (.tok .Equal), .opt Spec.Peg.never] []
          pos.val val.«end».val a rs f c10 ?_
        simp only [SQ_ref]
        exact a6

end seedbed_python.parser
