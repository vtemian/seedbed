import Proofs.Parser.ListLoop
import Proofs.Parser.NamedExpression
import Proofs.Parser.SliceParts
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem agree_err_any {F : Nat → Option (Spec.Res Spec.Value)} {f : Nat}
    {Q Q' : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop} {err : error.ParseError}
    (h : Agree F f Q' L (.Err err)) : Agree F f Q L (.Err err) := by
  cases err <;> exact h

abbrev stepItems : List (Spec.Peg Spec.Rule) := [.tok .Colon, .opt (.ref .expression)]

theorem agree_tok_yes (src : List Nat) (toks : List Spec.Tok) (k : token.TokenKind)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hk : Spec.kindAt toks p = some k)
    (h : Agree (fun n => SQ src toks n rest (acc ++ [.tok p]) (p + 1)) f Q L r) :
    Agree (fun n => SQ src toks n (.tok k :: rest) acc p) f Q L r := by
  have : (fun n => SQ src toks n (.tok k :: rest) acc p) = fun n =>
      SQ src toks n rest (acc ++ [.tok p]) (p + 1) := by
    funext n
    rw [SQ_tok]
    simp [hk]
  rw [this]
  exact h

theorem solid_of_kind (toks : alloc.vec.Vec token.Token) (p : Nat) (k : token.TokenKind)
    (hp : p < toks.val.length) (hk : (toks.val[p]).kind = k) (hl : Spec.isLayoutKind k = false) :
    SolidEnd toks (p + 1) := by
  refine ⟨by scalar_tac, by scalar_tac, ?_⟩
  simp only [Nat.add_sub_cancel, hk, hl]

def SSAgree (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos f : Nat) (nodes : View) :
    core.result.Result (Option tree.NodeId × Usize) error.ParseError → Prop
  | .Ok (o, e) => ∃ (c : Spec.PTree Spec.Value) (nc : Option Spec.Node), OMeans nodes o nc ∧
      Spec.sliceStep c = nc ∧ (e.val = pos ∨ SolidEnd toks e.val) ∧ pos ≤ e.val ∧ e.val ≤ toks.val.length ∧
      ∀ acc, Eventually (fun n => SQ (specSrc src) (specToks toks) n [.opt (.seq stepItems)] acc pos)
        (.ok (.seq (acc ++ [c])) e.val)
  | .Err err => ∀ acc, Agree (fun n => SQ (specSrc src) (specToks toks) n [.opt (.seq stepItems)] acc pos) f
      (fun _ _ => True) nodes.Big (.Err err)

theorem slice_step_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hE : RuleSpec toks src .expression expression.parse_expression x)
    (seeds : Seeds) (s : Parser) (pos : Usize) (he : EndsEof toks)
    (hfit : SeedsFit .expression seeds pos.val) (hg : Good toks s) (hq : pos.val ≤ toks.val.length)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    display.slice_step src s pos x ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      IfOk r (MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
        MemoSolid toks s'.memo.val) ∧ SSAgree toks src pos.val f (viewOf s') r ⦄ := by
  have ht := hg.1
  unfold display.slice_step
  step with at_kind_spec s pos .Colon (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Colon ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    have hkt : (toks.val[pos.val]).kind = .Colon := by
      have := ht
      subst this
      exact hkk
    step with optional_expression_spec toks src x f hf hE seeds s i he
      (SeedsFit.later hfit (by rw [hi']; scalar_tac)) hg (by rw [hi']; exact hnext) hml hm hms
      as ⟨r1, s1, g1, g2, g5, g6⟩
    rw [hi'] at g6
    cases r1 with
    | Ok val =>
      obtain ⟨o, e⟩ := val
      obtain ⟨ni, hoe⟩ := g6
      refine ⟨g1, g2, g5, .opt (some (.seq [.tok pos.val, .opt (ni.map (fun v => .val (.node v)))])), ni,
        hoe.1, ?_, ?_, ?_, ?_, fun acc => ?_⟩
      · simp [Spec.sliceStep, optNode_opt]
      · cases ni with
        | none =>
          obtain ⟨he', -⟩ := hoe.2
          right
          rw [he']
          exact solid_of_kind toks pos.val .Colon (by scalar_tac) hkt (by simp [Spec.isLayoutKind])
        | some v =>
          exact Or.inr hoe.2.2.2.2
      · cases ni with
        | none => obtain ⟨he', -⟩ := hoe.2; rw [he']; scalar_tac
        | some v => have := hoe.2.2.1; scalar_tac
      · cases ni with
        | none => obtain ⟨he', -⟩ := hoe.2; rw [he']; scalar_tac
        | some v => exact hoe.2.2.2.1
      · refine ev_optseq_ok _ _ stepItems [] acc pos.val e.val _ ?_ (eventually_const (fun n => rfl))
        exact ev_tok_yes _ _ .Colon _ [] pos.val hk'
          (oe_lift toks src _ _ o e ni hoe _ _ (eventually_const (fun n => by simp [SQ_nil])))
    | Err err =>
      refine ⟨g1, g2, trivial, fun acc => optseq_err toks src _ [] acc pos.val f _ err ?_⟩
      exact agree_tok_yes _ _ .Colon _ [] pos.val f hk'
        (agree_oe_err toks src _ _ f f (Nat.le_refl _) _ _ err g6)
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Colon ht (fun h => hb (hbb.mpr h))
    simp only [WP.spec_ok]
    refine ⟨hg, Grow.refl _, ⟨hm, hms⟩, .opt none, none, trivial, rfl, Or.inl rfl, Nat.le_refl _,
      hq, fun acc => ?_⟩
    exact ev_optseq_fail _ _ stepItems [] acc pos.val (ev_tok_no _ _ .Colon _ [] pos.val hk')
      (eventually_const (fun n => rfl))


abbrev sliceAlt0 : Spec.Peg Spec.Rule :=
  .seq [.opt (.ref .expression), .tok .Colon, .opt (.ref .expression), .opt (.seq stepItems)]

theorem sliceActionZero (toks : List Spec.Tok) (p q x : Nat)
    (a b c : Spec.PTree Spec.Value) :
    Spec.pythonGrammar.action src toks .slice p q (.alt 0 (.seq [a, .tok x, b, c])) =
      .node (.slice (Spec.optNode a) (Spec.optNode b) (Spec.sliceStep c) (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.spineAction, Spec.sliceAction]

theorem slice_range_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .slice seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hE : RuleSpec toks src .expression expression.parse_expression x)
    (hN : RuleSpec toks src .named_expression expression.parse_named_expression x) :
    AltSpec toks src seeds pos display.slice_raw x
      (fun n => (cx (specSrc src) (specToks toks) pos.val n sliceAlt0).bind (chooseNext 0
        ((cx (specSrc src) (specToks toks) pos.val n (passAlt .named_expression)).bind
          (chooseNext 1 (some .fail))))) f
      (ActQ (specSrc src) (specToks toks) .slice pos.val) := by
  intro s hg hml hm hms
  have hfitE : SeedsFit .expression seeds pos.val := SeedsFit.lower hfit (by decide)
  unfold display.slice_raw
  step with optional_expression_spec toks src x f hf hE seeds s pos he hfitE hg hp hml hm hms
    as ⟨r1, s1, g1, g2, g5, g6⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err err =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨g1, g2, trivial, trivial, trivial, agree_first ?_ (by simp)⟩
      exact agree_oe_err toks src _ pos.val f f (Nat.le_refl _) _ _ err g6
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    obtain ⟨o1, a1⟩ := val
    simp only []
    obtain ⟨n1, hoe1⟩ := g6
    have hpa : pos.val ≤ a1.val := by
      cases n1 with
      | none => obtain ⟨he', -⟩ := hoe1.2; scalar_tac
      | some v => have := hoe1.2.2.1; scalar_tac
    step with at_kind_spec s1 a1 .Colon (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      as ⟨b1, hb1⟩
    split
    · rename_i hbb1
      obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
      have hk1' := kindAt_of_at toks s1 a1.val .Colon g1.1 hlt1 hk1
      have hnext := next_lt_at he g1.1 hlt1 hk1 (by simp)
      have hkt : (toks.val[a1.val]'(by rw [← g1.1]; exact hlt1)).kind = .Colon := by
        have := g1.1
        subst this
        exact hk1
      step as ⟨i, hi⟩
      have hi' : i.val = a1.val + 1 := hi
      step with optional_expression_spec toks src x f hf hE seeds s1 i he
        (SeedsFit.later hfitE (by rw [hi']; scalar_tac)) g1 (by rw [hi']; exact hnext)
        (by rw [g2.1]; exact hml) g5.1 g5.2 as ⟨r2, s2, h1, h2, h5, h6⟩
      rw [hi'] at h6
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err err =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          refine ⟨h1, g2.trans h2, trivial, trivial, trivial, agree_first ?_ (by simp)⟩
          exact agree_oe toks src _ pos.val o1 a1 n1 hoe1 _ [] f
            (agree_tok_yes _ _ .Colon _ _ a1.val f hk1'
              (agree_oe_err toks src _ _ f f (Nat.le_refl _) _ _ err h6))
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨o2, a2⟩ := val1
        simp only []
        obtain ⟨n2, hoe2⟩ := h6
        have hsa2 : SolidEnd toks a2.val := by
          cases n2 with
          | none =>
            obtain ⟨he', -⟩ := hoe2.2
            rw [he']
            exact solid_of_kind toks a1.val .Colon (by rw [← g1.1]; exact hlt1) hkt (by simp [Spec.isLayoutKind])
          | some v => exact hoe2.2.2.2.2
        have hpa2 : a1.val + 1 ≤ a2.val := by
          cases n2 with
          | none => obtain ⟨he', -⟩ := hoe2.2; scalar_tac
          | some v => have := hoe2.2.2.1; scalar_tac
        have ha2l : a2.val ≤ toks.val.length := by
          cases n2 with
          | none => obtain ⟨he', -⟩ := hoe2.2; scalar_tac
          | some v => exact hoe2.2.2.2.1
        step with slice_step_spec toks src x f hf hE seeds s2 a2 he
          (SeedsFit.later hfitE (by scalar_tac)) h1 ha2l (by rw [h2.1, g2.1]; exact hml) h5.1 h5.2
          as ⟨r3, s3, k1, k2, k5, k6⟩
        step as ⟨cf2, hcf2⟩
        cases cf2 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err err =>
            simp only [unbranch] at hcf2
            subst hcf2
            step*
            obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
            refine ⟨k1, g2.trans (h2.trans k2), trivial, trivial, trivial, agree_first ?_ (by simp)⟩
            exact agree_oe toks src _ pos.val o1 a1 n1 hoe1 _ [] f
              (agree_tok_yes _ _ .Colon _ _ a1.val f hk1'
                (agree_oe toks src _ _ o2 a2 n2 hoe2 _ _ f (agree_err_any (k6 _))))
        | Continue val3 =>
          simp only [unbranch] at hcf2
          subst hcf2
          obtain ⟨o3, e⟩ := val3
          simp only []
          obtain ⟨c, nc, hm3, hsc, hend, hpe, hel, hev⟩ := k6
          have hse : SolidEnd toks e.val := by
            rcases hend with h | h
            · rw [h]; exact hsa2
            · exact h
          have hpe' : pos.val < e.val := by scalar_tac
          step with finish_range toks s3 (.Expr (.Slice o1 o2 o3)) pos e k1 hr hpe' hel
            as ⟨r4, s4, f1, f2, f3, f4⟩
          rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hh1, hh2, hv⟩
          · exact ⟨f1, g2.trans (h2.trans (k2.trans f2)), trivial, trivial, trivial, hbig⟩
          · obtain ⟨hs0, hs1, hs2⟩ := hse
            refine ⟨f1, g2.trans (h2.trans (k2.trans f2)), ⟨by scalar_tac, hel, ?_⟩, ⟨hs0, hs1, hs2⟩,
              ⟨by rw [f3]; exact MemoCorrect.grow k5.1 f2.2, by rw [f3]; exact k5.2⟩,
              agree_first ?_ (by simp)⟩
            · rw [viewOf_nodes hv]
              simp [hid]
            refine ⟨.seq [.opt (n1.map (fun v => .val (.node v))), .tok a1.val,
              .opt (n2.map (fun v => .val (.node v))), c], ?_, ?_⟩
            · have hh := oe_lift toks src _ pos.val o1 a1 n1 hoe1 (.tok .Colon :: [.opt (.ref .expression), .opt (.seq stepItems)]) []
                (x := .ok (.seq [.opt (n1.map (fun v => .val (.node v))), .tok a1.val,
                  .opt (n2.map (fun v => .val (.node v))), c]) e.val)
                (ev_tok_yes _ _ .Colon _ _ a1.val hk1'
                  (oe_lift toks src _ _ o2 a2 n2 hoe2 [.opt (.seq stepItems)] _
                    (hev ([.opt (n1.map (fun v => .val (.node v)))] ++ [.tok a1.val] ++
                      [.opt (n2.map (fun v => .val (.node v)))]))))
              exact hh
            · refine ⟨.slice n1 n2 nc (Spec.extra (specToks toks) pos.val e.val), ?_, ?_⟩
              · simp only [sliceActionZero, optNode_opt, hsc]
              · rw [extra_range toks pos.val e.val hp hs1 hs0 hs2, hv]
                have hl3 : (viewOf s1).Sub (viewOf s3) := h2.2.trans k2.2
                have hl3' : (viewOf s2).Sub (viewOf s3) := k2.2
                exact slice_node_means (viewOf s3) id o1 o2 o3 _ n1 n2 nc
                  (by simpa [viewOf, treeView] using hid) (hoe1.1.grow hl3) (hoe2.1.grow hl3') hm3
    · rename_i hbb1
      have hk1' := kindAt_of_not_at toks s1 a1.val .Colon g1.1 (fun h => hbb1 (hb1.mpr h))
      have hmiss : Eventually (fun n => cx (specSrc src) (specToks toks) pos.val n sliceAlt0) .fail :=
        oe_lift toks src _ pos.val o1 a1 n1 hoe1 _ [] (ev_tok_no _ _ .Colon _ _ a1.val hk1')
      have hmono := cx_mono (specSrc src) (specToks toks) pos.val sliceAlt0
      have hpass : ∀ q v, Spec.pythonGrammar.action (specSrc src) (specToks toks) .slice pos.val q
          (.alt 1 (.seq [.val (.node v)])) = .node v := by
        intro q v
        simp [grammar_action, Spec.spineAction, Spec.sliceAction, Spec.passOn]
      cases o1
      case' some id =>
        simp only []
        step with plain_index_spec s1 pos a1 x (by have := hr.2.1; scalar_tac) as ⟨plain, hplain⟩
        split
        · obtain ⟨_, hp', hq'⟩ := hplain (by assumption)
          rw [g1.1] at hp' hq'
          cases n1 with
          | none => exact False.elim hoe1.1
          | some v =>
            obtain ⟨hsa, _, hel, hse⟩ := hoe1.2
            have hmv : Means (viewOf s1) id v := hoe1.1
            have hid := MeansAll.lt (MeansAll.single hmv) id (List.mem_singleton_self id)
            have hev := ev_run (named_of_plain hp' hq' hsa)
            simp only [matched, bind_ok, WP.spec_ok]
            refine ⟨g1, g2, ⟨hpa, hel, hid⟩, hse, g5, agree_next hmono hmiss (agree_last ?_)⟩
            exact ⟨.seq [.val (.node v)], lift_ref_ev _ _ .named_expression [] [] _ _ _ hev
              (eventually_const (fun _ => rfl)), ⟨v, hpass _ _, hmv⟩⟩
      all_goals
        refine WP.spec_mono (pass_alt toks src seeds .slice .named_expression 1 _ pos x f hpass
          (SeedsFit.lower hfit (by decide)) he hp hf hN s1 g1 (by rw [g2.1]; exact hml) g5.1 g5.2) ?_
        rintro ⟨r2, s2⟩ ⟨k1, k2, k3, k4, k5, k6⟩
        exact ⟨k1, g2.trans k2, k3, k4, k5, agree_next hmono hmiss (agree_last k6)⟩

end seedbed_python.parser
