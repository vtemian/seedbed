import Proofs.Parser.DefinitionFunctionColon
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem function_returns_eq :
    definition.function_returns = tokThen .Rarrow expression.parse_expression := by
  funext src s pos x
  unfold definition.function_returns tokThen
  rfl

theorem OptMeans.of_means {l : View} {n : tree.NodeId} {v : Spec.Node} (h : Means l n v) :
    OptMeans l (some n) (some v) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun K' hK' => ?_⟩
  have := meaning_le_gen (View.Sub.refl l) K K' hK' n v hK
  simp [this]

theorem fn_tail_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .function_def_raw seeds pos.val) (he : EndsEof toks)
    (hE : RuleSpec st toks src .expression expression.parse_expression x)
    (hF : RuleSpec st toks src .func_type_comment definition.parse_func_type_comment x)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (s s1 : Parser) (head : definition.FunctionHead) (decs : Slice tree.NodeId) (i : Usize)
    (isA : Bool) (k : Nat) (av : Spec.Node) (tv dv : List Spec.Node)
    (acc : List (Spec.PTree Spec.Value))
    (hpos : pos.val < head.next.val) (hstart : head.start.val = pos.val)
    (hA : head.is_async = isA) (hti : i.val < toks.val.length)
    (htr : head.name = (toks.val[i.val]'hti).range) (hel : head.empty_at.val < toks.val.length)
    (hg1 : Good toks s1) (hgr : Grow s s1) (hml : s1.memo.val.length = toks.val.length)
    (hmem : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val)
    (hav1 : ∀ a, head.params = some a → Means (viewOf s1) a av)
    (hav2 : head.params = none → av = .arguments [] [] none [] [] none []
      (Spec.extra (specToks toks) head.empty_at.val head.empty_at.val))
    (hmt : MeansAll (viewOf s1) head.type_params.val tv) (hmd : MeansAll (viewOf s1) decs.val dv)
    (hact : FnAct st (specSrc src) (specToks toks) pos.val k isA (Spec.tokSpan (specToks toks) i.val)
      tv av acc) :
    definition.function_tail src s1 x decs head ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n fnTailItems acc head.next.val) f
        (FunQ st (specSrc src) (specToks toks) pos.val k dv) s r s' ⦄ := by
  unfold definition.function_tail
  rw [function_returns_eq]
  step with tok_then_alt st toks src seeds .Rarrow .expression expression.parse_expression head.next x f
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) he hf
    (SeedsFit.later hfit (by scalar_tac)) hE s1 hg1 hml hmem hms as ⟨r, s2, h1⟩
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h1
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
      refine ⟨k1, hgr.trans k2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o => exact ev_optseq_error st _ _ _ _ _ _ k6
      | TooDeep o => exact optseq_none st _ _ _ _ _ _ _ k6
      | TooLarge => exact k6
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only [bind_ok]
      refine WP.spec_mono (fn_colon_spec st toks src seeds hr pos x f hf hfit he hF hB s s2 head none decs
        head.next i isA k av none tv dv acc (.opt none) rfl (by scalar_tac) hstart hA hti htr hel k1
        (hgr.trans k2) (by rw [k2.1]; exact hml) k5.1 k5.2 (fun a h => (hav1 a h).grow k2.2) hav2
        (OptMeans.none _) (hmt.grow k2.2) (hmd.grow k2.2) hact) ?_
      rintro ⟨r2, s3⟩ ⟨t1, t2, t3, t4, t5, t6⟩
      exact ⟨t1, t2, t3, t4, t5, lift_optseq_miss st _ _ _ _ _ _ _ k6 t6⟩
    | some hit =>
      simp only [bind_ok]
      obtain ⟨t, hev, v, htv, hmv⟩ := k6
      subst htv
      obtain ⟨k31, k32, k33⟩ := k3
      refine WP.spec_mono (fn_colon_spec st toks src seeds hr pos x f hf hfit he hF hB s s2 head
        (some hit.value) decs hit.«end» i isA k av (some v) tv dv acc
        (.opt (some (.seq [.tok head.next.val, .val (.node v)]))) rfl (by scalar_tac) hstart hA hti htr
        hel k1 (hgr.trans k2) (by rw [k2.1]; exact hml) k5.1 k5.2 (fun a h => (hav1 a h).grow k2.2) hav2
        (OptMeans.of_means hmv) (hmt.grow k2.2) (hmd.grow k2.2) hact) ?_
      rintro ⟨r2, s3⟩ ⟨t1, t2, t3, t4, t5, t6⟩
      exact ⟨t1, t2, t3, t4, t5, lift_optseq_hit st _ _ _ _ _ _ _ _ _ hev t6⟩

end seedbed_python.parser
