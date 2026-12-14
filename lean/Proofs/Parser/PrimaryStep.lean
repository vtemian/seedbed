import Proofs.Parser.PrimaryCallTail
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem action_atom_pass (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) (v : Spec.Node) :
    (Spec.grammar st).action src toks .primary p q (.alt 4 (.seq [.val (.node v)])) = .node v := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.primaryAction,
    Spec.passOn]

theorem pass_seeded (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (b : Spec.Res Spec.Value) (pos x : Usize) (he : EndsEof toks)
    (hfit : SeedsFit .primary seeds pos.val) (hp : pos.val < toks.val.length)
    (hN : (Spec.grammar st).leader .atom ≠ some .primary)
    (hT : RuleSpec st toks src .atom expression.parse_atom x) :
    AltSpec st toks src (addSeed seeds .Primary pos.val b) pos expression.parse_atom x
      (fun n => bx st (specSrc src) (specToks toks) .primary pos.val b n (passAlt .atom)) (x.val / 2)
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes (.alt 4 t) hit) := by
  intro s hg hml hm hms
  step with hT (addSeed seeds .Primary pos.val b) s pos he
    (SeedsFit.add (rule := .atom) _ hfit (by simp [rank, specRule])) hg hp hml hm hms as ⟨r3, s3, hpost⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hpost
  have hF3 : (fun n => bx st (specSrc src) (specToks toks) .primary pos.val b n (passAlt .atom)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .atom).bind
        (tailRes (fun tr => .seq [tr])) :=
    funext (fun n => passAlt_exec st _ _ _ _ b .atom hN (by simp) n)
  have hA3 := agree_tail (k := fun tr => .seq [tr])
    (Q' := fun t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val (viewOf s3) (.alt 4 t) hit)
    (agree_of_agrees c6 (Q := fun t hit => ∃ v, t = .val (.node v) ∧ Means (viewOf s3) hit.value v)
      (fun v _ h => ⟨v, rfl, h⟩))
    (fun t hit ⟨v, htv, hmv⟩ => ⟨v, by rw [htv]; exact action_atom_pass st _ _ _ v, hmv⟩)
  rw [← hF3] at hA3
  exact ⟨c1, c2, c3, c4, IfOk.and c5 c7, hA3⟩

theorem primary_dispatch (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (he : EndsEof toks)
    (hfit : SeedsFit (specRule .Primary) seeds pos.val) (hp : pos.val < toks.val.length)
    (hN : (Spec.grammar st).leader .atom ≠ some .primary)
    (hA : RuleSpec st toks src .atom expression.parse_atom x)
    (hG : RuleSpec st toks src .genexp expression.parse_genexp x)
    (hAr : ArgsSpec st toks src .arguments expression.parse_arguments x)
    (hS : RuleSpec st toks src .slices expression.parse_slices x) (hr : Room toks) :
    DispatchSpecG st toks src seeds .Primary pos x := by
  intro s b hz hlt hg hml hm hms
  rw [primary_dispatch_eq, primary_raw_eq]
  by_cases hx : x.val = 0
  · obtain rfl := hz hx
    refine WP.spec_mono (orElse_zero _ _ src s pos x (seedThen_zero .Primary attrTail src s pos x hx)) ?_
    rintro ⟨r, s1⟩ ⟨h1, o, h2⟩
    subst h1 h2
    refine ⟨hg, Grow.refl _, trivial, trivial, trivial, ?_, fun _ => ⟨o, rfl⟩⟩
    have hxz : x.val / 2 = 0 := by rw [hx]
    show roundOf st (specSrc src) (specToks toks) (specRule .Primary) pos.val (x.val / 2) .fail = none
    rw [hxz, round_chain_gen st (specSrc src) (specToks toks) (specRule .Primary) pos.val .fail
      [.seq [.ref .primary, .tok .Dot, .tok .Name], .seq [.ref .primary, .ref .genexp],
        .seq [.ref .primary, .tok .Lpar, .opt (.ref .arguments), .tok .Rpar],
        .seq [.ref .primary, .tok .Lsqb, .ref .slices, .tok .Rsqb]] (passAlt .atom) rfl 0]
    refine (congrArg (Option.map _) (chainTo_none _ _ _ ?_
      (passAlt_zero st _ _ (specRule .Primary) .atom _ .fail hN (by simp [specRule])))).trans rfl
    · intro a' ha'
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl | rfl | rfl <;> exact Or.inl (bx_seq_fail st _ _ _ _ _ 0)
  · have hx' : 0 < x.val := by scalar_tac
    have hfq : ∀ N q, pos.val < q → SeedsFit N seeds q := fun N q h => SeedsFit.later hfit h
    have A0 := seed_then_spec st toks src seeds b pos x .Primary [.tok .Dot, .tok .Name] attrTail
      (x.val / 2) (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes (.alt 0 t) hit)
      he hx' hlt hp hfit (attr_tail_spec st toks src _ pos x (x.val / 2) hr)
    have A1 := seed_then_spec st toks src seeds b pos x .Primary [.ref .genexp] genTail
      (x.val / 2) (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes (.alt 1 t) hit)
      he hx' hlt hp hfit (gen_tail_spec st toks src _ pos x (x.val / 2) (Nat.le_refl _) he hr hG)
    have A2 := seed_then_spec st toks src seeds b pos x .Primary
      [.tok .Lpar, .opt (.ref .arguments), .tok .Rpar] callTail
      (x.val / 2) (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes (.alt 2 t) hit)
      he hx' hlt hp hfit (call_tail_spec st toks src _ pos x (x.val / 2) (Nat.le_refl _) he hr hAr)
    have A3 := seed_then_spec st toks src seeds b pos x .Primary [.tok .Lsqb, .ref .slices, .tok .Rsqb] subTail
      (x.val / 2) (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes (.alt 3 t) hit)
      he hx' hlt hp hfit (sub_tail_spec st toks src _ pos x (x.val / 2) (Nat.le_refl _) he hr hS)
    have A4 := pass_seeded st toks src seeds b pos x he hfit hp hN hA
    have hmono : ∀ e, Mono (fun n => bx st (specSrc src) (specToks toks) (specRule .Primary) pos.val b n e) :=
      fun e => bx_mono st _ _ _ _ _ e
    have C4 := last_spec st toks src (addSeed seeds .Primary pos.val b) pos x expression.parse_atom _ (x.val / 2) 4
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes t hit) A4
    have C3 := orElse_spec st toks src (addSeed seeds .Primary pos.val b) pos x (seedThen .Primary subTail)
      expression.parse_atom _ _ (x.val / 2) 3
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes t hit) (hmono _) A3 C4
    have C2 := orElse_spec st toks src (addSeed seeds .Primary pos.val b) pos x (seedThen .Primary callTail)
      _ _ _ (x.val / 2) 2
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes t hit) (hmono _) A2 C3
    have C1 := orElse_spec st toks src (addSeed seeds .Primary pos.val b) pos x (seedThen .Primary genTail)
      _ _ _ (x.val / 2) 1
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes t hit) (hmono _) A1 C2
    have C := orElse_spec st toks src (addSeed seeds .Primary pos.val b) pos x (seedThen .Primary attrTail)
      _ _ _ (x.val / 2) 0
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes t hit) (hmono _) A0 C1
    refine WP.spec_mono (C s hg hml hm hms) ?_
    rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
    refine ⟨a1, a2, a3, a4, a5, round_of_agree (fun n => round_chain_gen st _ _ _ _ b
      [.seq [.ref .primary, .tok .Dot, .tok .Name], .seq [.ref .primary, .ref .genexp],
        .seq [.ref .primary, .tok .Lpar, .opt (.ref .arguments), .tok .Rpar],
        .seq [.ref .primary, .tok .Lsqb, .ref .slices, .tok .Rsqb]] (passAlt .atom) rfl n) a6,
      fun h => absurd h hx⟩

theorem parse_primary_step (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hA : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .atom expression.parse_atom c)
    (hG : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .genexp expression.parse_genexp c)
    (hAr : ∀ c, c.val + 1 = b.val → ArgsSpec st toks src .arguments expression.parse_arguments c)
    (hS : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .slices expression.parse_slices c) :
    RuleSpec st toks src .primary expression.parse_primary b := by
  rw [parse_primary_eq]
  exact lr_stepG .Primary st toks src b (by simp [specRule, Spec.Rule.leftRecursive])
    (by simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, specRule, Spec.Rule.leftRecursive])
    (fun seeds pos x he hfit hp hx => primary_dispatch st toks src seeds pos x he hfit hp
      (by simp [grammar_leader, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leader])
      (hA x hx) (hG x hx) (hAr x hx) (hS x hx) hr)

end seedbed_python.parser
