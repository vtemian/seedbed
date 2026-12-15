import Proofs.Parser.TPrimaryStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem tp_atom_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (b : Spec.Res Spec.Value) (pos x : Usize) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hfit : SeedsFit .t_primary seeds pos.val)
    (hN : Spec.pythonGrammar.leader .atom ≠ some .t_primary)
    (hK : Spec.pythonGrammar.leader .t_lookahead ≠ some .t_primary)
    (hA : RuleSpec toks src .atom expression.parse_atom x)
    (hL : LookaheadSpec toks src x) :
    AltSpec toks src (addSeed seeds .TPrimary pos.val b) pos (refThen expression.parse_atom atomTailP) x
      (fun n => bx (specSrc src) (specToks toks) .t_primary pos.val b n tpAtomAlt) (x.val / 2)
      (fun nodes t hit => ActQ (specSrc src) (specToks toks) .t_primary pos.val nodes (.alt 4 t) hit) := by
  have hF : (fun n => bx (specSrc src) (specToks toks) .t_primary pos.val b n tpAtomAlt) =
      fun n => cx (specSrc src) (specToks toks) pos.val n (.seq (.ref .atom :: [.ahead (.ref .t_lookahead)])) :=
    funext (fun n => bx_atom_alt _ _ _ n b hN hK)
  rw [hF]
  exact ref_then_spec toks src (addSeed seeds .TPrimary pos.val b) .atom expression.parse_atom pos x
    [.ahead (.ref .t_lookahead)] atomTailP (x.val / 2)
    (fun nodes t hit => ActQ (specSrc src) (specToks toks) .t_primary pos.val nodes (.alt 4 t) hit)
    he hp (Nat.le_refl _) (SeedsFit.add (rule := .atom) _ hfit (by decide))
    (fun M q hq => SeedsFit.add_later b hfit hq) hA
    (atom_tailP_spec toks src _ pos x (x.val / 2) (Nat.le_refl _) he hL (fun q hq => by
      rcases Nat.eq_or_lt_of_le hq with h | h
      · subst h
        exact SeedsFit.add (rule := .t_lookahead) _ hfit (by decide)
      · exact SeedsFit.add_later b hfit h))

theorem tp_dispatch (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (he : EndsEof toks)
    (hfit : SeedsFit (specRule .TPrimary) seeds pos.val) (hp : pos.val < toks.val.length)
    (hN : Spec.pythonGrammar.leader .atom ≠ some .t_primary)
    (hK : Spec.pythonGrammar.leader .t_lookahead ≠ some .t_primary)
    (hA : RuleSpec toks src .atom expression.parse_atom x)
    (hG : RuleSpec toks src .genexp expression.parse_genexp x)
    (hAr : ArgsSpec toks src .arguments expression.parse_arguments x)
    (hS : RuleSpec toks src .slices expression.parse_slices x)
    (hL : LookaheadSpec toks src x) (hr : Room toks) :
    DispatchSpecG toks src seeds .TPrimary pos x := by
  intro s b hz hlt hg hml hm hms
  rw [tp_dispatch_eq, tp_raw_eq]
  by_cases hx : x.val = 0
  · obtain rfl := hz hx
    refine WP.spec_mono (orElse_zero _ _ src s pos x (seedThen_zero .TPrimary attrTailP src s pos x hx)) ?_
    rintro ⟨r, s1⟩ ⟨h1, o, h2⟩
    subst h1 h2
    refine ⟨hg, Grow.refl _, trivial, trivial, trivial, ?_, fun _ => ⟨o, rfl⟩⟩
    have hxz : x.val / 2 = 0 := by rw [hx]
    show roundOf (specSrc src) (specToks toks) (specRule .TPrimary) pos.val (x.val / 2) .fail = none
    rw [hxz, round_chain_gen (specSrc src) (specToks toks) (specRule .TPrimary) pos.val .fail
      [.seq [.ref .t_primary, .tok .Dot, .tok .Name, .ahead (.ref .t_lookahead)],
        .seq [.ref .t_primary, .tok .Lsqb, .ref .slices, .tok .Rsqb, .ahead (.ref .t_lookahead)],
        .seq [.ref .t_primary, .ref .genexp, .ahead (.ref .t_lookahead)],
        .seq [.ref .t_primary, .tok .Lpar, .opt (.ref .arguments), .tok .Rpar, .ahead (.ref .t_lookahead)]]
      tpAtomAlt rfl 0]
    refine (congrArg (Option.map _) (chainTo_none _ _ _ ?_ ?_)).trans rfl
    · intro a' ha'
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl | rfl | rfl <;> exact Or.inl (bx_seq_fail _ _ _ _ _ 0)
    · show bx _ _ .t_primary _ _ 0 tpAtomAlt = none
      rw [bx_atom_alt _ _ _ _ _ hN hK]
      rfl
  · have hx' : 0 < x.val := by scalar_tac
    have A0 := seed_then_spec toks src seeds b pos x .TPrimary
      [.tok .Dot, .tok .Name, .ahead (.ref .t_lookahead)] attrTailP
      (x.val / 2) (fun nodes t hit => ActQ (specSrc src) (specToks toks) .t_primary pos.val nodes (.alt 0 t) hit)
      he hx' hlt hp hfit (attr_tailP_spec toks src _ pos x (x.val / 2) he hr (Nat.le_refl _) hL)
    have A1 := seed_then_spec toks src seeds b pos x .TPrimary
      [.tok .Lsqb, .ref .slices, .tok .Rsqb, .ahead (.ref .t_lookahead)] subTailP
      (x.val / 2) (fun nodes t hit => ActQ (specSrc src) (specToks toks) .t_primary pos.val nodes (.alt 1 t) hit)
      he hx' hlt hp hfit (sub_tailP_spec toks src _ pos x (x.val / 2) he hr (Nat.le_refl _) hS hL)
    have A2 := seed_then_spec toks src seeds b pos x .TPrimary
      [.ref .genexp, .ahead (.ref .t_lookahead)] genTailP
      (x.val / 2) (fun nodes t hit => ActQ (specSrc src) (specToks toks) .t_primary pos.val nodes (.alt 2 t) hit)
      he hx' hlt hp hfit (gen_tailP_spec toks src _ pos x (x.val / 2) (Nat.le_refl _) he hr hG hL)
    have A3 := seed_then_spec toks src seeds b pos x .TPrimary
      [.tok .Lpar, .opt (.ref .arguments), .tok .Rpar, .ahead (.ref .t_lookahead)] callTailP
      (x.val / 2) (fun nodes t hit => ActQ (specSrc src) (specToks toks) .t_primary pos.val nodes (.alt 3 t) hit)
      he hx' hlt hp hfit (call_tailP_spec toks src _ pos x (x.val / 2) (Nat.le_refl _) he hr hAr hL)
    have A4 := tp_atom_alt toks src seeds b pos x he hp hfit hN hK hA hL
    have hmono : ∀ e, Mono (fun n => bx (specSrc src) (specToks toks) (specRule .TPrimary) pos.val b n e) :=
      fun e => bx_mono _ _ _ _ _ e
    have C4 := last_spec toks src (addSeed seeds .TPrimary pos.val b) pos x
      (refThen expression.parse_atom atomTailP) _ (x.val / 2) 4
      (fun nodes t hit => ActQ (specSrc src) (specToks toks) .t_primary pos.val nodes t hit) A4
    have C3 := orElse_spec toks src (addSeed seeds .TPrimary pos.val b) pos x (seedThen .TPrimary callTailP)
      _ _ _ (x.val / 2) 3
      (fun nodes t hit => ActQ (specSrc src) (specToks toks) .t_primary pos.val nodes t hit) (hmono _) A3 C4
    have C2 := orElse_spec toks src (addSeed seeds .TPrimary pos.val b) pos x (seedThen .TPrimary genTailP)
      _ _ _ (x.val / 2) 2
      (fun nodes t hit => ActQ (specSrc src) (specToks toks) .t_primary pos.val nodes t hit) (hmono _) A2 C3
    have C1 := orElse_spec toks src (addSeed seeds .TPrimary pos.val b) pos x (seedThen .TPrimary subTailP)
      _ _ _ (x.val / 2) 1
      (fun nodes t hit => ActQ (specSrc src) (specToks toks) .t_primary pos.val nodes t hit) (hmono _) A1 C2
    have C := orElse_spec toks src (addSeed seeds .TPrimary pos.val b) pos x (seedThen .TPrimary attrTailP)
      _ _ _ (x.val / 2) 0
      (fun nodes t hit => ActQ (specSrc src) (specToks toks) .t_primary pos.val nodes t hit) (hmono _) A0 C1
    refine WP.spec_mono (C s hg hml hm hms) ?_
    rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
    refine ⟨a1, a2, a3, a4, a5, round_of_agree (fun n => round_chain_gen _ _ _ _ b
      [.seq [.ref .t_primary, .tok .Dot, .tok .Name, .ahead (.ref .t_lookahead)],
        .seq [.ref .t_primary, .tok .Lsqb, .ref .slices, .tok .Rsqb, .ahead (.ref .t_lookahead)],
        .seq [.ref .t_primary, .ref .genexp, .ahead (.ref .t_lookahead)],
        .seq [.ref .t_primary, .tok .Lpar, .opt (.ref .arguments), .tok .Rpar, .ahead (.ref .t_lookahead)]]
      tpAtomAlt rfl n) a6, fun h => absurd h hx⟩

theorem parse_t_primary_step 
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hA : ∀ c, c.val + 1 = b.val → RuleSpec toks src .atom expression.parse_atom c)
    (hG : ∀ c, c.val + 1 = b.val → RuleSpec toks src .genexp expression.parse_genexp c)
    (hAr : ∀ c, c.val + 1 = b.val → ArgsSpec toks src .arguments expression.parse_arguments c)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec toks src .slices expression.parse_slices c)
    (hL : ∀ c, c.val + 1 = b.val → LookaheadSpec toks src c) :
    RuleSpec toks src .t_primary target.parse_t_primary b := by
  rw [parse_tprimary_eq]
  exact lr_stepG .TPrimary toks src b (by simp [specRule, Spec.Rule.leftRecursive])
    (by simp [grammar_leftRec, specRule, Spec.Rule.leftRecursive])
    (fun seeds pos x he hfit hp hx => tp_dispatch toks src seeds pos x he hfit hp
      (by simp [grammar_leader, Spec.Rule.leader])
      (by simp [grammar_leader, Spec.Rule.leader])
      (hA x hx) (hG x hx) (hAr x hx) (hS x hx) (hL x hx) hr)

end seedbed_python.parser
