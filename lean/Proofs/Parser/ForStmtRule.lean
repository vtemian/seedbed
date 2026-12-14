import Proofs.Parser.ForStmtCore
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def forBody : RuleFn := fun source state pos val => do
  let o ← compound.flavor_at state pos token.TokenKind.KwFor
  match o with
  | none => let r1 ← no_match tree.NodeId
            ok (r1, state)
  | some flavor => forAfterM flavor source state pos val

theorem parse_for_stmt_eq : compound.parse_for_stmt = viaDescend forBody := by
  funext src s pos x
  unfold compound.parse_for_stmt viaDescend forBody forAfterM forBlockM forElseM
  rfl

def FlavorFacts (toks : alloc.vec.Vec token.Token) (pos : Nat) : Option compound.Flavor → Prop
  | none => Spec.kindAt (specToks toks) pos ≠ some .KwFor ∧
      (Spec.kindAt (specToks toks) pos ≠ some .KwAsync ∨ Spec.kindAt (specToks toks) (pos + 1) ≠ some .KwFor)
  | some .Plain => Spec.kindAt (specToks toks) pos = some .KwFor ∧ pos + 1 + 0 < toks.val.length
  | some .Async => Spec.kindAt (specToks toks) pos = some .KwAsync ∧
      Spec.kindAt (specToks toks) (pos + 1) = some .KwFor ∧ pos + 2 < toks.val.length

theorem flavor_at_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize) (he : EndsEof toks)
    (hg : Good toks s) :
    compound.flavor_at s pos .KwFor ⦃ o => FlavorFacts toks pos.val o ⦄ := by
  have ht := hg.1
  unfold compound.flavor_at
  step with at_kind_spec s pos .KwFor (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨b, hb⟩
  split
  · rename_i hbt
    obtain ⟨hlt, hk⟩ := hb.mp hbt
    have hk' := kindAt_of_at toks s pos.val .KwFor ht hlt hk
    have hn := next_lt_at he ht hlt hk (by simp)
    step*
    exact ⟨hk', by scalar_tac⟩
  · rename_i hbt
    have hk0 := kindAt_of_not_at toks s pos.val .KwFor ht (fun h => hbt (hb.mpr h))
    step with at_kind_spec s pos .KwAsync (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      as ⟨b1, hb1⟩
    split
    · rename_i hb1t
      obtain ⟨hlt, hk⟩ := hb1.mp hb1t
      have hk1 := kindAt_of_at toks s pos.val .KwAsync ht hlt hk
      have hn := next_lt_at he ht hlt hk (by simp)
      step as ⟨i, hi⟩
      have hi' : i.val = pos.val + 1 := hi
      step with at_kind_spec s i .KwFor (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
        as ⟨b2, hb2⟩
      split
      · rename_i hb2t
        obtain ⟨hlt2, hk2⟩ := hb2.mp hb2t
        have hk3 := kindAt_of_at toks s i.val .KwFor ht hlt2 hk2
        rw [hi'] at hk3
        have hn2 := next_lt_at he ht hlt2 hk2 (by simp)
        rw [hi'] at hn2
        step*
        exact ⟨hk1, hk3, hn2⟩
      · rename_i hb2t
        have hk3 := kindAt_of_not_at toks s i.val .KwFor ht (fun h => hb2t (hb2.mpr h))
        rw [hi'] at hk3
        step*
        exact ⟨hk0, Or.inr hk3⟩
    · rename_i hb1t
      have hk1 := kindAt_of_not_at toks s pos.val .KwAsync ht (fun h => hb1t (hb1.mpr h))
      step*
      exact ⟨hk0, Or.inl hk1⟩

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat)

theorem for_F_plain (hA : Spec.kindAt toks p = some .KwFor) :
    (cx st src toks p n forAlt0).bind (chooseNext 0 ((cx st src toks p n forAlt1).bind (chooseNext 1 (some .fail)))) =
      SQx st src toks 0 n (.ref .star_targets :: forTail) [.tok p] (p + 1) := by
  simp [cx_seq, forAlt0, forAlt1, SQ_tok, hA, SQx, chooseNext]

theorem for_F_async (hA : Spec.kindAt toks p = some .KwAsync) (hF : Spec.kindAt toks (p + 1) = some .KwFor) :
    (cx st src toks p n forAlt0).bind (chooseNext 0 ((cx st src toks p n forAlt1).bind (chooseNext 1 (some .fail)))) =
      SQx st src toks 1 n (.ref .star_targets :: forTail) [.tok p, .tok (p + 1)] (p + 2) := by
  simp [cx_seq, forAlt0, forAlt1, SQ_tok, hA, hF, SQx, chooseNext]

theorem for_F_none (hA : Spec.kindAt toks p ≠ some .KwFor)
    (hB : Spec.kindAt toks p ≠ some .KwAsync ∨ Spec.kindAt toks (p + 1) ≠ some .KwFor) :
    (cx st src toks p n forAlt0).bind (chooseNext 0 ((cx st src toks p n forAlt1).bind (chooseNext 1 (some .fail)))) =
      some .fail := by
  rcases hB with hB | hB <;>
  simp [cx_seq, forAlt0, forAlt1, SQ_tok, hA, hB, chooseNext]

end

theorem for_disp_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (he : EndsEof toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .for_stmt seeds pos.val)
    (hS : RuleSpec st toks src .star_targets target.parse_star_targets x)
    (hX : RuleSpec st toks src .star_expressions expression.parse_star_expressions x)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (hE : ListSpec st toks src .else_block compound.parse_else_block x) :
    AltSpecS st toks src seeds pos forBody x
      (fun n => (cx st (specSrc src) (specToks toks) pos.val n forAlt0).bind
        (chooseNext 0 ((cx st (specSrc src) (specToks toks) pos.val n forAlt1).bind (chooseNext 1 (some .fail)))))
      f (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .for_stmt pos.val nodes t hit) := by
  intro s hg hml hm hms
  unfold forBody
  step with flavor_at_spec toks s pos he hg as ⟨o, ho⟩
  cases o with
  | none =>
    obtain ⟨h1, h2⟩ := ho
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
      eventually_const (fun n => for_F_none st _ _ pos.val n h1 h2)⟩
  | some fl =>
    cases fl with
    | Plain =>
      obtain ⟨h1, h2⟩ := ho
      simp only []
      have hFe : (fun n => (cx st (specSrc src) (specToks toks) pos.val n forAlt0).bind
          (chooseNext 0 ((cx st (specSrc src) (specToks toks) pos.val n forAlt1).bind (chooseNext 1 (some .fail))))) =
          fun n => SQx st (specSrc src) (specToks toks) (forIdx .Plain) n (.ref .star_targets :: forTail)
            (forPre .Plain pos.val) (pos.val + flavorLen .Plain) := by
        funext n
        exact for_F_plain st _ _ pos.val n h1
      rw [hFe]
      exact for_after_spec st toks src seeds hr he .Plain pos x f hf hfit (by simp [flavorLen]; scalar_tac)
        hS hX hB hE s hg hml hm hms
    | Async =>
      obtain ⟨h1, h2, h3⟩ := ho
      simp only []
      have hFe : (fun n => (cx st (specSrc src) (specToks toks) pos.val n forAlt0).bind
          (chooseNext 0 ((cx st (specSrc src) (specToks toks) pos.val n forAlt1).bind (chooseNext 1 (some .fail))))) =
          fun n => SQx st (specSrc src) (specToks toks) (forIdx .Async) n (.ref .star_targets :: forTail)
            (forPre .Async pos.val) (pos.val + flavorLen .Async) := by
        funext n
        exact for_F_async st _ _ pos.val n h1 h2
      rw [hFe]
      exact for_after_spec st toks src seeds hr he .Async pos x f hf hfit (by simp [flavorLen]; scalar_tac)
        hS hX hB hE s hg hml hm hms

theorem for_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (hr : Room toks)
    (x : Usize)
    (hS : RuleSpec st toks src .star_targets target.parse_star_targets x)
    (hX : RuleSpec st toks src .star_expressions expression.parse_star_expressions x)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (hE : ListSpec st toks src .else_block compound.parse_else_block x) :
    RawSpecS st toks src .for_stmt forBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altS st toks src seeds .for_stmt _ x pos s _ (fun n => ?_) hg hml hm hms
    (for_disp_alt st toks src seeds hr he pos x _ (by scalar_tac) hfit hS hX hB hE)
  rw [chain_run st _ _ .for_stmt pos.val [forAlt0] forAlt1 (for_not_leftRec st) (for_body st) n]
  rfl

theorem parse_for_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .star_targets target.parse_star_targets c)
    (hX : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .star_expressions expression.parse_star_expressions c)
    (hB : ∀ c, c.val + 1 = b.val → ListSpec st toks src .block compound.parse_block c)
    (hE : ∀ c, c.val + 1 = b.val → ListSpec st toks src .else_block compound.parse_else_block c) :
    StmtSpec st toks src .for_stmt compound.parse_for_stmt b := by
  rw [parse_for_stmt_eq]
  exact desc_stmt_step st toks src .for_stmt forBody b
    (fun c hc => for_raw_step st toks src hr c (hS c hc) (hX c hc) (hB c hc) (hE c hc))

end seedbed_python.parser
