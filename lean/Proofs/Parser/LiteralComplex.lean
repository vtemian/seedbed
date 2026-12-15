import Proofs.Parser.LiteralSigned
import Proofs.Parser.KvPair
import Proofs.Parser.Binary
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem complex_finish (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos e : Usize) (f : Nat) (hr : Room toks) (s s2 : Parser)
    (kind : tree.NodeKind) (k : Nat) (nvf : Spec.Span → Spec.Node)
    (F : Nat → Option (Spec.Res Spec.Value)) (t : Spec.PTree Spec.Value)
    (hg2 : Good toks s2) (hgr : Grow s s2)
    (hmem : MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val)
    (hms : MemoSolid toks s2.memo.val)
    (hlt : pos.val < e.val) (hle : e.val ≤ toks.val.length) (hel : e.val - 1 < toks.val.length)
    (hsol : Spec.isLayoutKind (toks.val[e.val - 1]).kind = false)
    (hmeans : ∀ id range, id.val = (viewOf s2).nodes.length →
      Means ((viewOf s2).push ⟨kind, range⟩) id (nvf (specSpan range)))
    (hev : Eventually F (.ok t e.val))
    (hact : Spec.pythonGrammar.action (specSrc src) (specToks toks) .complex_number pos.val e.val
      (.alt k t) = .node (nvf (Spec.extra (specToks toks) pos.val e.val))) :
    action.finish s2 kind pos e ⦃ r4 s4 => AltPost toks src seeds pos F f
      (fun nodes t hit => ActQ (specSrc src) (specToks toks) .complex_number pos.val nodes (.alt k t) hit)
      s r4 s4 ⦄ := by
  have hpl : pos.val < toks.val.length := by scalar_tac
  step with finish_range toks s2 kind pos e hg2 hr hlt hle as ⟨r4, s4, f1, f2, f3, f4⟩
  rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl', hel', hn⟩
  · exact ⟨f1, hgr.trans f2, trivial, trivial, trivial, hlen⟩
  · refine ⟨f1, hgr.trans f2, ⟨by scalar_tac, hle, by rw [viewOf_nodes hn]; simp [hid]⟩,
      ⟨by scalar_tac, hel, hsol⟩,
      ⟨by rw [f3]; exact MemoCorrect.grow hmem f2.2, by rw [f3]; exact hms⟩,
      t, hev, ⟨nvf (Spec.extra (specToks toks) pos.val e.val), hact, ?_⟩⟩
    rw [extra_range toks pos.val e.val hpl hel (by scalar_tac) hsol, hn]
    exact hmeans id _ hid

theorem cn_err (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (e : error.ParseError)
    (a : Agrees (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    Agree (fun n => (Spec.run Spec.pythonGrammar (specSrc src) (specToks toks) n [] q N).bind
      (kont (specSrc src) (specToks toks) n rest acc)) f Q nodes.Big (.Err e) := by
  cases e with
  | InvalidSyntax o =>
    exact eventually_bind (ev_run a) (eventually_const (fun n => by simp [kont, resOf]))
  | TooDeep o =>
    show (Spec.run Spec.pythonGrammar (specSrc src) (specToks toks) f [] q N).bind _ = none
    rw [run_none_of_parseRule (parseRule_none_le _ _ hf a)]
    rfl
  | TooLarge => exact a

def complexAlt (k : token.TokenKind) : Spec.Peg Spec.Rule :=
  .seq [.ref .signed_real_number, .tok k, .ref .imaginary_number]

def complexFn (which : pattern.Complex) : RuleFn :=
  fun src s pos x => pattern.complex src s pos x which

theorem complex_second (src : List Nat) (toks : List Spec.Tok) (n q : Nat)
    (k : token.TokenKind) (t : Spec.PTree Spec.Value) (hk : Spec.kindAt toks q = some k) :
    SQ src toks n [.tok k, .ref .imaginary_number] ([] ++ [t]) q =
      (Spec.run Spec.pythonGrammar src toks n [] (q + 1) .imaginary_number).bind
        (kont src toks n [] ([] ++ [t] ++ [.tok q])) := by
  rw [SQ_tok]
  simp only [hk, ↓reduceIte]
  rw [SQ_ref]

theorem complex_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (which : pattern.Complex) (k : token.TokenKind) (op : tree.Operator) (i : Nat)
    (hct : pattern.complex_token which = ok k) (hco : pattern.complex_operator which = ok op)
    (hkd : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k) (hne : k ≠ .EndOfFile)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hr : Room toks)
    (hfit : SeedsFit .complex_number seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hact : ∀ q a j b, Spec.pythonGrammar.action (specSrc src) (specToks toks) .complex_number pos.val q
      (.alt i (.seq [.val (.node a), .tok j, .val (.node b)])) =
        .node (.binOp a op b (Spec.extra (specToks toks) pos.val q)))
    (hS : RuleSpec toks src .signed_real_number pattern.parse_signed_real_number x)
    (hI : RuleSpec toks src .imaginary_number pattern.parse_imaginary_number x) :
    AltSpec toks src seeds pos (complexFn which) x
      (fun n => cx (specSrc src) (specToks toks) pos.val n (complexAlt k)) f
      (fun nodes t hit => ActQ (specSrc src) (specToks toks) .complex_number pos.val nodes (.alt i t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx (specSrc src) (specToks toks) pos.val n (complexAlt k)) = fun n =>
      (Spec.run Spec.pythonGrammar (specSrc src) (specToks toks) n [] pos.val .signed_real_number).bind
        (kont (specSrc src) (specToks toks) n [.tok k, .ref .imaginary_number] []) := by
    funext n
    show SQ _ _ n _ [] pos.val = _
    rw [SQ_ref]
  rw [hF]
  unfold complexFn pattern.complex
  step with hS seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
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
      exact ⟨g1, g2, trivial, trivial, trivial, cn_err toks src _ _ _ _ hf _ _ _ _ g6⟩
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none toks src _ _ _ _ g6⟩
    | some real =>
      simp only []
      obtain ⟨v1, hsa1, hmv1⟩ := g6
      obtain ⟨h31, h32, h33⟩ := g3
      rw [hct]
      simp only [bind_ok]
      step with at_kind_spec s1 real.«end» k hkd as ⟨b1, hb1⟩
      split
      · rename_i hbb1
        obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
        have hk1' := kindAt_of_at toks s1 real.«end».val k g1.1 hlt1 hk1
        have hnext := next_lt_at he g1.1 hlt1 hk1 hne
        step as ⟨i2, hi⟩
        have hi' : i2.val = real.«end».val + 1 := hi
        have hsec : ∀ n, kont (specSrc src) (specToks toks) n [.tok k, .ref .imaginary_number] []
            (resOf (.matched (.node v1) real.«end».val)) =
            (Spec.run Spec.pythonGrammar (specSrc src) (specToks toks) n [] (real.«end».val + 1)
              .imaginary_number).bind
              (kont (specSrc src) (specToks toks) n [] ([] ++ [.val (.node v1)] ++ [.tok real.«end».val])) :=
          fun n => complex_second _ _ n _ k _ hk1'
        step with hI seeds s1 i2 he (SeedsFit.later hfit (by rw [hi']; scalar_tac)) g1
          (by rw [hi']; exact hnext) (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, h2⟩
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h2
        rw [hi'] at c6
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
            refine ⟨c1, g2.trans c2, trivial, trivial, trivial, ?_⟩
            refine agree_bind (run_mono_fn _ _ _ _) (ev_run hsa1) ?_
            simp only [funext hsec]
            exact cn_err toks src _ _ _ _ hf _ _ _ _ c6
        | Continue val2 =>
          simp only [unbranch] at hcf2
          subst hcf2
          cases val2 with
          | none =>
            simp only []
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
            refine ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩, ?_⟩
            exact eventually_bind (ev_run hsa1) (by
              simp only [funext hsec]
              exact lc_none toks src _ _ _ _ c6)
          | some imag =>
            simp only []
            obtain ⟨v2, hsa2, hmv2⟩ := c6
            obtain ⟨d1, d2, d3⟩ := c3
            rw [hco]
            simp only [bind_ok]
            obtain ⟨e0, hel, hsol⟩ := c4
            have hev : Eventually (fun n => (Spec.run Spec.pythonGrammar (specSrc src) (specToks toks) n [] pos.val
                .signed_real_number).bind
                (kont (specSrc src) (specToks toks) n [.tok k, .ref .imaginary_number] []))
                (.ok (.seq [.val (.node v1), .tok real.«end».val, .val (.node v2)]) imag.«end».val) :=
              eventually_bind (ev_run hsa1) (by
                simp only [funext hsec]
                exact eventually_bind (ev_run hsa2) (eventually_const (fun n => by simp [kont, resOf, SQ_nil])))
            exact complex_finish toks src seeds pos imag.«end» f hr s s2
              (.Expr (.BinOp real.value op imag.value)) i
              (fun sp => .binOp v1 op v2 sp) _ _ c1 (g2.trans c2) c5 c7 (by scalar_tac) d2 hel hsol
              (fun id range hid => binop_means (viewOf s2) id real.value imag.value op range v1 v2 hid
                (hmv1.grow c2.2) hmv2)
              hev (hact _ _ _ _)
      · rename_i hbb1
        have hk1' := kindAt_of_not_at toks s1 real.«end».val k g1.1 (fun h => hbb1 (hb1.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind (ev_run hsa1) (eventually_const (fun n => by
          simp [kont, resOf, SQ_tok, hk1']))⟩

def complexNumberBody : RuleFn := orElse (complexFn .Add) (complexFn .Subtract)

theorem parse_complex_number_eq : pattern.parse_complex_number = viaDescend complexNumberBody := by
  funext src s pos x
  unfold pattern.parse_complex_number viaDescend complexNumberBody orElse complexFn
  rfl

theorem complex_number_body : Spec.pythonGrammar.body .complex_number =
    .choice ([complexAlt .Plus] ++ [complexAlt .Minus]) := rfl

theorem complex_number_not_leftRec :
    Spec.pythonGrammar.leftRec .complex_number = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem plus_kind (k' : token.TokenKind) :
    k'.read_discriminant = token.TokenKind.Plus.read_discriminant ↔ k' = .Plus := by
  cases k' <;> simp [token.TokenKind.read_discriminant]

theorem complex_number_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec toks src .signed_real_number pattern.parse_signed_real_number x)
    (hI : RuleSpec toks src .imaginary_number pattern.parse_imaginary_number x) :
    RawSpec toks src .complex_number complexNumberBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold complexNumberBody
  refine raw_of_alt toks src seeds .complex_number _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec toks src seeds pos x _ _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono (specSrc src) (specToks toks) pos.val (complexAlt .Plus))
      (complex_alt toks src seeds .Add .Plus .Add 0 rfl rfl plus_kind (by simp) pos x _ (by scalar_tac) hr
        hfit he hp
        (fun q a j b => by simp [grammar_action, Spec.spineAction,
          Spec.binaryRule, Spec.binary]) hS hI)
      (last_spec toks src seeds pos x _ _ _ 1 _
        (complex_alt toks src seeds .Subtract .Minus .Sub 1 rfl rfl minus_kind (by simp) pos x _
          (by scalar_tac) hr hfit he hp
          (fun q a j b => by simp [grammar_action, Spec.spineAction,
            Spec.binaryRule, Spec.binary]) hS hI)))
  rw [chain_run _ _ .complex_number pos.val [complexAlt .Plus] (complexAlt .Minus)
    (complex_number_not_leftRec) (complex_number_body) n]
  rfl

theorem parse_complex_number_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .signed_real_number pattern.parse_signed_real_number c)
    (hI : ∀ c, c.val + 1 = b.val →
      RuleSpec toks src .imaginary_number pattern.parse_imaginary_number c) :
    RuleSpec toks src .complex_number pattern.parse_complex_number b := by
  rw [parse_complex_number_eq]
  exact desc_rule_step toks src .complex_number complexNumberBody b
    (fun c hc => complex_number_raw_step toks src hr c (hS c hc) (hI c hc))

end seedbed_python.parser
