import Proofs.Parser.WithStmtRule
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem with_disp_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (he : EndsEof toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .with_stmt seeds pos.val)
    (hW : RuleSpec st toks src .with_item compound.parse_with_item x)
    (hB : ListSpec st toks src .block compound.parse_block x) :
    AltSpecS st toks src seeds pos withBody x
      (fun n => chainTo [cx st (specSrc src) (specToks toks) pos.val n withAlt0,
        cx st (specSrc src) (specToks toks) pos.val n withAlt1,
        cx st (specSrc src) (specToks toks) pos.val n withAlt2] 0
        (cx st (specSrc src) (specToks toks) pos.val n withAlt3))
      f (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .with_stmt pos.val nodes t hit) := by
  intro s hg hml hm hms
  unfold withBody
  step with flavor_at_with_spec toks s pos he hg as ⟨o, ho⟩
  cases o with
  | none =>
    obtain ⟨h1, h2⟩ := ho
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
      eventually_const (fun n => with_F_none st _ _ pos.val n h1 h2)⟩
  | some fl =>
    cases fl with
    | Plain =>
      obtain ⟨h1, h2⟩ := ho
      simp only []
      have hFe : (fun n => chainTo [cx st (specSrc src) (specToks toks) pos.val n withAlt0,
          cx st (specSrc src) (specToks toks) pos.val n withAlt1,
          cx st (specSrc src) (specToks toks) pos.val n withAlt2] 0
          (cx st (specSrc src) (specToks toks) pos.val n withAlt3)) =
          Fw st (specSrc src) (specToks toks) .Plain pos.val (pos.val + flavorLen .Plain) := by
        funext n
        exact with_F_plain st _ _ pos.val n h1
      rw [hFe]
      exact with_after_spec st toks src seeds hr he .Plain pos x f hf hfit (by simp [flavorLen]; scalar_tac)
        hW hB s hg hml hm hms
    | Async =>
      obtain ⟨h1, h2, h3⟩ := ho
      simp only []
      have hFe : (fun n => chainTo [cx st (specSrc src) (specToks toks) pos.val n withAlt0,
          cx st (specSrc src) (specToks toks) pos.val n withAlt1,
          cx st (specSrc src) (specToks toks) pos.val n withAlt2] 0
          (cx st (specSrc src) (specToks toks) pos.val n withAlt3)) =
          Fw st (specSrc src) (specToks toks) .Async pos.val (pos.val + flavorLen .Async) := by
        funext n
        exact with_F_async st _ _ pos.val n h1 h2
      rw [hFe]
      exact with_after_spec st toks src seeds hr he .Async pos x f hf hfit (by simp [flavorLen]; scalar_tac)
        hW hB s hg hml hm hms

theorem with_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (hr : Room toks)
    (x : Usize)
    (hW : RuleSpec st toks src .with_item compound.parse_with_item x)
    (hB : ListSpec st toks src .block compound.parse_block x) :
    RawSpecS st toks src .with_stmt withBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altS st toks src seeds .with_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (with_disp_alt st toks src seeds hr he pos x _ (by scalar_tac) hfit hW hB)
  rw [chain_run st _ _ .with_stmt pos.val [withAlt0, withAlt1, withAlt2] withAlt3 (with_not_leftRec st)
    (with_body st) n]
  rfl

theorem parse_with_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hW : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .with_item compound.parse_with_item c)
    (hB : ∀ c, c.val + 1 = b.val → ListSpec st toks src .block compound.parse_block c) :
    StmtSpec st toks src .with_stmt compound.parse_with_stmt b := by
  rw [parse_with_stmt_eq]
  exact desc_stmt_step st toks src .with_stmt withBody b
    (fun c hc => with_raw_step st toks src hr c (hW c hc) (hB c hc))

end seedbed_python.parser
