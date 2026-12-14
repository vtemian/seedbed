import Proofs.Parser.KvPair
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem agreeG_of_agreesG {T : Type} [Hitty T] {st : Spec.Stubs} {src : List Nat}
    {toks : List Spec.Tok} {r : Spec.Rule} {q f : Nat} {nodes : View}
    {Q : Spec.PTree Spec.Value → Hit T → Prop}
    {res : core.result.Result (Option (Hit T)) error.ParseError}
    (h : AgreesG st src toks r q f nodes res)
    (hq : ∀ v hit, Hitty.mean hit.value v nodes → Q (.val v) hit) :
    AgreeG (fun n => Spec.run (Spec.grammar st) src toks n [] q r) f Q (nodes.Big) res := by
  match res, h with
  | .Ok none, h => exact ev_run h
  | .Ok (some hit), ⟨v, h1, h2⟩ => exact ⟨_, ev_run h1, hq v hit h2⟩
  | .Err (.InvalidSyntax _), h => exact ev_run h
  | .Err (.TooDeep _), h => exact run_none_of_parseRule h
  | .Err .TooLarge, h => exact h

theorem pass_altG {T : Type} [Hitty T] (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (R N : Spec.Rule) (i : Nat) (fN : PairFnT T) (pos y : Usize) (f : Nat)
    (hact : ∀ q v, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q (.alt i (.seq [.val v])) = v)
    (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hf : f ≤ y.val / 2) (hT : SpecG st toks src N fN y) :
    AltSpecG st toks src seeds pos fN y (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt N)) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) := by
  intro s hg hml hm hms
  refine WP.spec_mono (hT seeds s pos he hfit hg hp hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨c1, c2, c3, c4, c5, c6, c7⟩
  have hA := agreeG_tail (k := fun tr => .seq [tr])
    (Q' := fun t hit => ActQG st (specSrc src) (specToks toks) R pos.val (viewOf s1) (.alt i t) hit)
    (agreeG_of_agreesG (agreesG_fuel_le st _ _ N _ _ hf _ c6)
      (Q := fun t hit => ∃ v, t = .val v ∧ Hitty.mean hit.value v (viewOf s1))
      (fun v _ h => ⟨v, rfl, h⟩))
    (fun t hit ⟨v, htv, hmv⟩ => ⟨v, by rw [htv]; exact hact _ v, hmv⟩)
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt N)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val N).bind
        (tailRes (fun tr => .seq [tr])) := funext (fun n => passX st _ _ pos.val n N)
  rw [← hF] at hA
  exact ⟨c1, c2, c3, c4, IfOk.and c5 c7, hA⟩

theorem unpActionHolds (st : Spec.Stubs) (toks : List Spec.Tok) (p q c : Nat) (a : Spec.Node) :
    (Spec.grammar st).action src toks .double_starred_kvpair p q (.alt 0 (.seq [.tok c, .val (.node a)])) =
      .pair none a := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.doubleStarredKvpairAction]

theorem dskvPassHolds (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) (v : Spec.Value) :
    (Spec.grammar st).action src toks .double_starred_kvpair p q (.alt 1 (.seq [.val v])) = v := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.doubleStarredKvpairAction,
    Spec.passOn]

theorem unp_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit .double_starred_kvpair seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hB : RuleSpec st toks src .bitwise_or expression.parse_bitwise_or y) :
    AltSpecG st toks src seeds pos display.unpacked_pair y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt .DoubleStar .bitwise_or)) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) .double_starred_kvpair pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold display.unpacked_pair
  step with at_kind_spec s pos .DoubleStar (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .DoubleStar ht hlt hkk
    step as ⟨i1, hi1⟩
    step with hB seeds s i1 he (SeedsFit.later hfit (by scalar_tac)) hg
      (by rw [hi1]; exact next_lt_at he ht hlt hkk (by simp)) hml hm hms as ⟨r1, s1, h1'⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1'
    rw [hi1] at g6
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt .DoubleStar .bitwise_or)) =
        fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1) .bitwise_or).bind
          (tailRes (fun tr => .seq [.tok pos.val, tr])) :=
      funext (fun n => preAlt_yes st _ _ pos.val n .DoubleStar .bitwise_or hk')
    have hA := agree_tail (k := fun tr => .seq [.tok pos.val, tr]) (Q' := fun _ _ => True)
      (agree_of_agrees (agrees_fuel_le st _ _ .bitwise_or _ _ (by scalar_tac : f ≤ y.val / 2) _ g6)
        (Q := fun _ _ => True) (fun _ _ _ => trivial))
      (fun _ _ _ => trivial)
    rw [← hF] at hA
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err err =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        subst_vars
        refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
        cases err <;> exact hA
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit KvT))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, hA⟩
      | some operand =>
        simp only []
        step as ⟨r2, hr2⟩
        subst hr2
        obtain ⟨v, hsa, hmv⟩ := g6
        refine ⟨g1, g2, ⟨by have := g3.1; scalar_tac, g3.2.1, ⟨fun k hk => by simp at hk, g3.2.2⟩⟩, g4, ⟨g5, g7⟩,
          .seq [.tok pos.val, .val (.node v)], ?_, .pair none v, unpActionHolds st _ _ _ _ _, none, v, rfl, trivial,
          hmv⟩
        rw [hF]
        exact eventually_bind (ev_run hsa) (eventually_const (fun _ => rfl))
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit KvT))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => preAlt_no st _ _ _ n .DoubleStar
      .bitwise_or (kindAt_of_not_at toks s pos.val .DoubleStar ht (fun h => hb (hbb.mpr h))))⟩

def dskvBody : PairFnT KvT := orElseG display.unpacked_pair display.parse_kvpair

theorem parse_dskv_eq : display.parse_double_starred_kvpair = viaDescendG dskvBody := by
  funext src s pos x
  unfold display.parse_double_starred_kvpair viaDescendG dskvBody orElseG
  congr 1
  funext r
  congr 1
  funext cf
  cases cf
  · dsimp only []
    congr 1
    funext p
    obtain ⟨r1, state1⟩ := p
    dsimp only [uncurry]
    congr 1
    funext cf1
    cases cf1
    · dsimp only []
      rename_i val1
      cases val1 <;> rfl
    · rfl
  · rfl

theorem dskv_body (st : Spec.Stubs) : (Spec.grammar st).body .double_starred_kvpair =
    .choice ([preAlt .DoubleStar .bitwise_or] ++ [passAlt .kvpair]) := rfl

theorem dskv_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .double_starred_kvpair = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem dskv_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (x : Usize)
    (hB : RuleSpec st toks src .bitwise_or expression.parse_bitwise_or x)
    (hK : SpecG st toks src .kvpair display.parse_kvpair x) :
    RawSpecG st toks src .double_starred_kvpair dskvBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold dskvBody
  refine raw_of_altG st toks src seeds .double_starred_kvpair _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElseG_spec st toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (preAlt .DoubleStar .bitwise_or))
      (unp_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hB)
      (last_specG st toks src seeds pos x _ _ _ 1 _
        (pass_altG st toks src seeds .double_starred_kvpair .kvpair 1 _ pos x _
          (fun q v => dskvPassHolds st _ _ q v) (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hK)))
  rw [chain_run st _ _ .double_starred_kvpair pos.val [preAlt .DoubleStar .bitwise_or] (passAlt .kvpair)
    (dskv_not_leftRec st) (dskv_body st) n]
  rfl

theorem parse_double_starred_kvpair_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize)
    (hB : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .bitwise_or expression.parse_bitwise_or c)
    (hK : ∀ c, c.val + 1 = b.val → SpecG st toks src .kvpair display.parse_kvpair c) :
    SpecG st toks src .double_starred_kvpair display.parse_double_starred_kvpair b := by
  rw [parse_dskv_eq]
  exact desc_g_step st toks src .double_starred_kvpair dskvBody b
    (fun c hc => dskv_raw_step st toks src c (hB c hc) (hK c hc))

end seedbed_python.parser
