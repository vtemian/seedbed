import Proofs.Parser.AssignmentTarget
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem ann_tgt_fin_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (y pos : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks)
    (hfit : SeedsFit Spec.Rule.assignment seeds pos.val)
    (hA : RuleSpec st toks src Spec.Rule.annotated_rhs statement.parse_annotated_rhs y)
    (_hpl : pos.val < toks.val.length) (target annotation : Hit tree.NodeId) (tv av : Spec.Node)
    (t : Spec.PTree Spec.Value) (c : Nat) (s3 : Parser) (hg : Good toks s3)
    (hml : s3.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s3) s3.memo.val)
    (hms : MemoSolid toks s3.memo.val) (hmt : Means (viewOf s3) target.value tv)
    (hmv : Means (viewOf s3) annotation.value av) (hlo : pos.val < annotation.«end».val)
    (hle : annotation.«end».val ≤ toks.val.length) (hsol : SolidEnd toks annotation.«end».val)
    (htsh : (∃ a b, t = .alt 0 (.seq [.tok a, .val (.node tv), .tok b])) ∨ t = .alt 1 (.val (.node tv))) :
    annTgtFin src pos y target annotation s3 ⦃ r s' => AltPost st toks src seeds pos
      (fun n => kont st (specSrc src) (specToks toks) n [annOpt] [t, .tok c]
        (.ok (.val (.node av)) annotation.«end».val)) f
      (fun nodes t' hit' => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes (.alt 1 t') hit')
      s3 r s' ⦄ := by
  unfold annTgtFin
  step with annotation_value_spec st toks src seeds hr y annotation.«end» f hf he hle
    (SeedsFit.later hfit (by scalar_tac)) hA ([t, .tok c] ++ [.val (.node av)]) s3 hg hml hm
    hms as ⟨r1, s2, b1, b2, b3⟩
  step as ⟨cf1, hcf1⟩
  cases cf1 with
  | Break residual =>
    cases residual with
    | Ok y' => exact nomatch y'
    | Err e =>
      simp only [unbranch] at hcf1
      subst hcf1
      step*
      subst_vars
      refine ⟨b1, b2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o => exact b3
      | TooDeep o => exact b3
      | TooLarge => exact b3
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    obtain ⟨vo, e⟩ := val1
    simp only []
    obtain ⟨c1, c2, c3, c4, c5, o, k, hmo, hev⟩ := b3
    have hsolE : SolidEnd toks e.val := by
      rcases c3 with h | h
      · rw [h]; exact hsol
      · exact h
    have hlt3 : pos.val < e.val := by scalar_tac
    step with finish_range toks s2 _ pos e b1 hr hlt3 c2 as ⟨r3, s4, f1, f2, f3, f4⟩
    have hm4 : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s4) s4.memo.val := by
      rw [f3]; exact c4.grow f2.2
    have hms4 : MemoSolid toks s4.memo.val := by rw [f3]; exact c5
    rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl', hel, hn3⟩
    · exact ⟨f1, b2.trans f2, trivial, trivial, trivial, hlen⟩
    · obtain ⟨hs0, hs1, hs2⟩ := hsolE
      have hev' : Eventually (fun n => kont st (specSrc src) (specToks toks) n [annOpt] [t, .tok c]
          (.ok (.val (.node av)) annotation.«end».val))
          (.ok (.seq [t, .tok c, .val (.node av),
            .opt (o.map (fun c' => .seq [.tok annotation.«end».val, .val (.node c')]))]) e.val) := hev
      refine ⟨f1, b2.trans f2, ⟨by scalar_tac, c2, by rw [viewOf_nodes hn3]; simp [hid]⟩,
        ⟨hs0, hs1, hs2⟩, ⟨hm4, hms4⟩,
        .seq [t, .tok c, .val (.node av),
          .opt (o.map (fun c' => .seq [.tok annotation.«end».val, .val (.node c')]))], hev', ?_⟩
      obtain ⟨kt, hkt⟩ := hmt.grow b2.2
      obtain ⟨ka, hka⟩ := hmv.grow b2.2
      refine ⟨.annAssign tv av o 0 (Spec.extra (specToks toks) pos.val e.val), ?_, ?_⟩
      · rcases htsh with ⟨a, b, rfl⟩ | rfl
        · exact assignment_act1 st _ _ _ _ a b c _ tv av o
        · exact assignment_act1b st _ _ _ _ c _ tv av o
      · rw [extra_range toks pos.val e.val hpl' hel hs0 hs2, hn3]
        have hmo' : vo.mapM (meaning (viewOf s2) (max kt (max ka k))) = some o :=
          optionMapM_le (fun a => meaning_le_gen (View.Sub.refl _) k _
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) a) vo o hmo
        exact annassign_means (viewOf s2) _ target.value annotation.value vo 0#u32 _ tv av o
          (max kt (max ka k)) (by rw [hid]; rfl)
          (meaning_le_gen (View.Sub.refl _) kt _ (Nat.le_max_left _ _) _ _ hkt)
          (meaning_le_gen (View.Sub.refl _) ka _
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) _ _ hka) hmo'

theorem ann_tgt_tail_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (y pos : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks)
    (hfit : SeedsFit Spec.Rule.assignment seeds pos.val)
    (hE : RuleSpec st toks src Spec.Rule.expression expression.parse_expression y)
    (hA : RuleSpec st toks src Spec.Rule.annotated_rhs statement.parse_annotated_rhs y)
    (hpl : pos.val < toks.val.length) (s2 : Parser) (target : Hit tree.NodeId) (tv : Spec.Node)
    (t : Spec.PTree Spec.Value) (hg : Good toks s2) (hml : s2.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val)
    (hms : MemoSolid toks s2.memo.val) (hmt : Means (viewOf s2) target.value tv)
    (hlo : pos.val ≤ target.«end».val) (_hle : target.«end».val ≤ toks.val.length)
    (htsh : (∃ a b, t = .alt 0 (.seq [.tok a, .val (.node tv), .tok b])) ∨ t = .alt 1 (.val (.node tv))) :
    annTgtTail src pos y target s2 ⦃ r s' => AltPost st toks src seeds pos
      (fun n => kont st (specSrc src) (specToks toks) n [.tok .Colon, .ref .expression, annOpt] []
        (.ok t target.«end».val)) f
      (fun nodes t' hit' => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes (.alt 1 t') hit')
      s2 r s' ⦄ := by
  have ht := hg.1
  unfold annTgtTail
  step with at_kind_spec s2 target.«end» .Colon (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨b1, hb1⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hb1.mp hb
    have hk' := kindAt_of_at toks s2 target.«end».val .Colon ht hlt hkk
    have hn := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = target.«end».val + 1 := hi
    have hF : (fun n => kont st (specSrc src) (specToks toks) n [.tok .Colon, .ref .expression, annOpt] []
        (.ok t target.«end».val)) = fun n =>
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] i.val .expression).bind
          (kont st (specSrc src) (specToks toks) n [annOpt] [t, .tok target.«end».val]) := by
      funext n
      simp only [kont, SQ_tok, hk', ↓reduceIte, SQ_ref, hi']
      rfl
    rw [hF]
    refine refK_spec st toks src seeds .expression expression.parse_expression pos i y f hf he
      (by scalar_tac) (SeedsFit.later hfit (by scalar_tac)) hE
      (fun n => kont st (specSrc src) (specToks toks) n [annOpt] [t, .tok target.«end».val])
      (fun _ => rfl) (fun _ => rfl)
      (fun nodes t' hit' => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes (.alt 1 t') hit')
      (annTgtFin src pos y target) s2 hg hml hm hms ?_
    intro s3 annotation av hgr hg3 hml3 hm3 hms3 hmv hho hsol
    exact ann_tgt_fin_spec st toks src seeds hr y pos f hf he hfit hA hpl target annotation tv av t
      target.«end».val s3 hg3 hml3 hm3 hms3 (hmt.grow hgr.2) hmv
      (by have := hho.1; rw [hi'] at this; scalar_tac) hho.2.1 hsol htsh
  · rename_i hb
    have hk' := kindAt_of_not_at toks s2 target.«end».val .Colon ht (fun h => hb (hb1.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
      eventually_const (fun n => by simp [kont, SQ_tok, hk'])⟩

theorem annotated_target_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit Spec.Rule.assignment seeds pos.val) (he : EndsEof toks)
    (hpl : pos.val < toks.val.length)
    (hP : RuleSpec st toks src Spec.Rule.single_target target.parse_single_target y)
    (hS : RuleSpec st toks src Spec.Rule.single_subscript_attribute_target
      target.parse_single_subscript_attribute_target y)
    (hE : RuleSpec st toks src Spec.Rule.expression expression.parse_expression y)
    (hA : RuleSpec st toks src Spec.Rule.annotated_rhs statement.parse_annotated_rhs y) :
    AltSpec st toks src seeds pos statement.annotated_target y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n annAlt1) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes (.alt 1 t) hit) := by
  rw [annotated_target_eq]
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n annAlt1) = fun n =>
      (cx st (specSrc src) (specToks toks) pos.val n annTarget).bind
        (kont st (specSrc src) (specToks toks) n [.tok .Colon, .ref .expression, annOpt] []) := by
    funext n
    show SQ st _ _ n _ [] pos.val = _
    rw [SQ_gen st _ _ n annTarget rfl]
    rfl
  rw [hF]
  unfold annTgtBody
  refine altK_spec st toks src seeds annTgtFn pos pos y f
    (fun n => cx st (specSrc src) (specToks toks) pos.val n annTarget)
    (cx_mono st (specSrc src) (specToks toks) pos.val annTarget) AsgTQ
    (anntgt_alt st toks src seeds pos y f hf hfit he hpl hP hS)
    (fun n => kont st (specSrc src) (specToks toks) n [.tok .Colon, .ref .expression, annOpt] [])
    (fun _ => rfl) (fun _ => rfl)
    (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes (.alt 1 t) hit)
    (annTgtTail src pos y) s hg hml hm hms ?_
  intro s1 hit t hgr hg1 hml1 hm1 hms1 hq hho hsol
  obtain ⟨tv, htsh, hmv⟩ := hq
  exact ann_tgt_tail_spec st toks src seeds hr y pos f hf he hfit hE hA hpl s1 hit tv t hg1 hml1 hm1 hms1 hmv
    hho.1 hho.2.1 htsh

end seedbed_python.parser
