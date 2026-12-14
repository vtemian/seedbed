import Proofs.Parser.PairStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def compareOpBody : PairFn :=
  orElseP expression.parse_eq_bitwise_or (orElseP expression.parse_noteq_bitwise_or (orElseP expression.parse_lte_bitwise_or (orElseP expression.parse_lt_bitwise_or (orElseP expression.parse_gte_bitwise_or (orElseP expression.parse_gt_bitwise_or (orElseP expression.parse_notin_bitwise_or (orElseP expression.parse_in_bitwise_or (orElseP expression.parse_isnot_bitwise_or (expression.parse_is_bitwise_or)))))))))

theorem parse_compare_op_bitwise_or_pair_eq :
    expression.parse_compare_op_bitwise_or_pair = viaDescendP compareOpBody := by
  funext src s pos b
  unfold expression.parse_compare_op_bitwise_or_pair viaDescendP compareOpBody orElseP
  rfl

theorem compare_op_body (st : Spec.Stubs) : (Spec.grammar st).body .compare_op_bitwise_or_pair =
    .choice ([passAlt .eq_bitwise_or, passAlt .noteq_bitwise_or, passAlt .lte_bitwise_or, passAlt .lt_bitwise_or, passAlt .gte_bitwise_or, passAlt .gt_bitwise_or, passAlt .notin_bitwise_or, passAlt .in_bitwise_or, passAlt .isnot_bitwise_or] ++ [passAlt .is_bitwise_or]) := rfl

theorem compare_op_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .compare_op_bitwise_or_pair = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem compare_op_actions (st : Spec.Stubs) (tk : List Spec.Tok) (p q : Nat) (i : Nat) (op : tree.CmpOperator)
    (v : Spec.Node) :
    (Spec.grammar st).action src tk .compare_op_bitwise_or_pair p q (.alt i (.seq [.val (.cmp op v)])) = .cmp op v := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.compareOperatorAction,
    Spec.passOn]

theorem compare_op_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (x : Usize)
    (heq : PairSpec st toks src .eq_bitwise_or expression.parse_eq_bitwise_or x)
    (hnoteq : PairSpec st toks src .noteq_bitwise_or expression.parse_noteq_bitwise_or x)
    (hlte : PairSpec st toks src .lte_bitwise_or expression.parse_lte_bitwise_or x)
    (hlt : PairSpec st toks src .lt_bitwise_or expression.parse_lt_bitwise_or x)
    (hgte : PairSpec st toks src .gte_bitwise_or expression.parse_gte_bitwise_or x)
    (hgt : PairSpec st toks src .gt_bitwise_or expression.parse_gt_bitwise_or x)
    (hnotin : PairSpec st toks src .notin_bitwise_or expression.parse_notin_bitwise_or x)
    (hin : PairSpec st toks src .in_bitwise_or expression.parse_in_bitwise_or x)
    (hisnot : PairSpec st toks src .isnot_bitwise_or expression.parse_isnot_bitwise_or x)
    (his : PairSpec st toks src .is_bitwise_or expression.parse_is_bitwise_or x) :
    RawSpecP st toks src .compare_op_bitwise_or_pair compareOpBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  have hact : ∀ q op v i, (Spec.grammar st).action (specSrc src) (specToks toks) .compare_op_bitwise_or_pair pos.val q
      (.alt i (.seq [.val (.cmp op v)])) = .cmp op v := fun q op v i => compare_op_actions st _ _ q i op v
  unfold compareOpBody
  refine raw_of_altP st toks src seeds .compare_op_bitwise_or_pair _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseP_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _ (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .eq_bitwise_or)) (pass_altP st toks src seeds .compare_op_bitwise_or_pair .eq_bitwise_or 0 _ pos x _ (fun q op v => hact q op v 0) (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) heq) (orElseP_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 1 _ (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .noteq_bitwise_or)) (pass_altP st toks src seeds .compare_op_bitwise_or_pair .noteq_bitwise_or 1 _ pos x _ (fun q op v => hact q op v 1) (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hnoteq) (orElseP_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 2 _ (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .lte_bitwise_or)) (pass_altP st toks src seeds .compare_op_bitwise_or_pair .lte_bitwise_or 2 _ pos x _ (fun q op v => hact q op v 2) (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hlte) (orElseP_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 3 _ (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .lt_bitwise_or)) (pass_altP st toks src seeds .compare_op_bitwise_or_pair .lt_bitwise_or 3 _ pos x _ (fun q op v => hact q op v 3) (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hlt) (orElseP_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 4 _ (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .gte_bitwise_or)) (pass_altP st toks src seeds .compare_op_bitwise_or_pair .gte_bitwise_or 4 _ pos x _ (fun q op v => hact q op v 4) (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hgte) (orElseP_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 5 _ (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .gt_bitwise_or)) (pass_altP st toks src seeds .compare_op_bitwise_or_pair .gt_bitwise_or 5 _ pos x _ (fun q op v => hact q op v 5) (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hgt) (orElseP_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 6 _ (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .notin_bitwise_or)) (pass_altP st toks src seeds .compare_op_bitwise_or_pair .notin_bitwise_or 6 _ pos x _ (fun q op v => hact q op v 6) (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hnotin) (orElseP_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 7 _ (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .in_bitwise_or)) (pass_altP st toks src seeds .compare_op_bitwise_or_pair .in_bitwise_or 7 _ pos x _ (fun q op v => hact q op v 7) (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hin) (orElseP_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 8 _ (cx_mono st (specSrc src) (specToks toks) pos.val (passAlt .isnot_bitwise_or)) (pass_altP st toks src seeds .compare_op_bitwise_or_pair .isnot_bitwise_or 8 _ pos x _ (fun q op v => hact q op v 8) (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hisnot) (last_specP st toks src seeds pos x _ _ _ 9 _ (pass_altP st toks src seeds .compare_op_bitwise_or_pair .is_bitwise_or 9 _ pos x _ (fun q op v => hact q op v 9) (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) his)))))))))))
  rw [chain_run st _ _ .compare_op_bitwise_or_pair pos.val [passAlt .eq_bitwise_or, passAlt .noteq_bitwise_or, passAlt .lte_bitwise_or, passAlt .lt_bitwise_or, passAlt .gte_bitwise_or, passAlt .gt_bitwise_or, passAlt .notin_bitwise_or, passAlt .in_bitwise_or, passAlt .isnot_bitwise_or] (passAlt .is_bitwise_or)
    (compare_op_not_leftRec st) (compare_op_body st) n]
  rfl

theorem parse_compare_op_bitwise_or_pair_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize)
    (heq : ∀ c, c.val + 1 = b.val → PairSpec st toks src .eq_bitwise_or expression.parse_eq_bitwise_or c)
    (hnoteq : ∀ c, c.val + 1 = b.val → PairSpec st toks src .noteq_bitwise_or expression.parse_noteq_bitwise_or c)
    (hlte : ∀ c, c.val + 1 = b.val → PairSpec st toks src .lte_bitwise_or expression.parse_lte_bitwise_or c)
    (hlt : ∀ c, c.val + 1 = b.val → PairSpec st toks src .lt_bitwise_or expression.parse_lt_bitwise_or c)
    (hgte : ∀ c, c.val + 1 = b.val → PairSpec st toks src .gte_bitwise_or expression.parse_gte_bitwise_or c)
    (hgt : ∀ c, c.val + 1 = b.val → PairSpec st toks src .gt_bitwise_or expression.parse_gt_bitwise_or c)
    (hnotin : ∀ c, c.val + 1 = b.val → PairSpec st toks src .notin_bitwise_or expression.parse_notin_bitwise_or c)
    (hin : ∀ c, c.val + 1 = b.val → PairSpec st toks src .in_bitwise_or expression.parse_in_bitwise_or c)
    (hisnot : ∀ c, c.val + 1 = b.val → PairSpec st toks src .isnot_bitwise_or expression.parse_isnot_bitwise_or c)
    (his : ∀ c, c.val + 1 = b.val → PairSpec st toks src .is_bitwise_or expression.parse_is_bitwise_or c) :
    PairSpec st toks src .compare_op_bitwise_or_pair expression.parse_compare_op_bitwise_or_pair b := by
  rw [parse_compare_op_bitwise_or_pair_eq]
  exact desc_pair_step st toks src .compare_op_bitwise_or_pair compareOpBody b
    (fun c hc => compare_op_raw_step st toks src c (heq c hc) (hnoteq c hc) (hlte c hc) (hlt c hc) (hgte c hc) (hgt c hc) (hnotin c hc) (hin c hc) (hisnot c hc) (his c hc))

end seedbed_python.parser
