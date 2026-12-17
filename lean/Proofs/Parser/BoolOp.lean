import Proofs.Parser.Repeat
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem boolop_means (l : View) (id : tree.NodeId) (op : tree.BoolOperator) (nl : tree.NodeList)
    (ids : List tree.NodeId) (vs : List Spec.Node) (range : text.TextRange) (k : Nat)
    (hid : id.val = l.nodes.length) (hs : slice l.lists nl.start.val nl.len.val = some ids)
    (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Expr (.BoolOp op nl), range⟩) id (.boolOp op vs (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.BoolOp op nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some vs :=
    listMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Expr (.BoolOp op nl), range⟩) k a) ids vs hm
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm', Option.map_some]

theorem bool_op_zero (op : tree.BoolOperator) (fN : RuleFn)
    (hop : ∀ src s pos x, parser.expression.bool_operand src s pos x op = fN src s pos x)
    (src : Slice U8) (s : Parser) (pos x : Usize)
    (hz : fN src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄) :
    parser.expression.bool_op src s pos x op ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄ := by
  unfold parser.expression.bool_op
  rw [hop]
  step with hz as ⟨r1, s1, h1, o, h2⟩
  subst h1 h2
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue y => simp [unbranch] at hcf
  | Break e =>
    cases e with
    | Ok y => exact nomatch y
    | Err e =>
      simp [unbranch] at hcf
      subst hcf
      step*
      simp_all [resErr]

def boolAlt (N : Spec.Rule) (k : token.TokenKind) : Spec.Peg Spec.Rule := .seq [.ref N, .plus (preAlt k N)]

def boolFn (op : tree.BoolOperator) : RuleFn := fun src s pos x => parser.expression.bool_op src s pos x op

theorem bool_separator_test (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (which : Separated) (hg : Good toks s) :
    ∃ k b, parser.separator which = ok k ∧ parser.«at» s pos k = ok b := by
  obtain ⟨k, hk⟩ : ∃ k, parser.separator which = ok k := by
    cases which <;> exact ⟨_, rfl⟩
  refine ⟨k, ?_⟩
  have ha := at_spec toks s pos k hg
  generalize parser.«at» s pos k = res at ha ⊢
  cases res
  · exact ⟨_, hk, rfl⟩
  · simp at ha
  · simp at ha

theorem bool_op_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R N : Spec.Rule) (op : tree.BoolOperator) (which : Separated) (fN : RuleFn) (k : token.TokenKind)
    (pos y : Usize) (f : Nat)
    (hop : ∀ src s pos x, parser.expression.bool_operand src s pos x op = fN src s pos x)
    (hsb : parser.expression.bool_separator op ⦃ w => w = which ⦄)
    (hsep : ∀ src s pos x, parser.separated_item src s pos x which = tokThen k fN src s pos x)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k) (hne : k ≠ .EndOfFile)
    (hact : ∀ q a items, Spec.pythonGrammar.action (specSrc src) (specToks toks) R pos.val q
      (.alt 0 (.seq [.val (.node a), .list items])) =
        .node (.boolOp op (a :: Spec.seconds items) (Spec.extra (specToks toks) pos.val q)))
    (hpass : ∀ q v, Spec.pythonGrammar.action (specSrc src) (specToks toks) R pos.val q
      (.alt 1 (.seq [.val (.node v)])) = .node v)
    (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hf : f ≤ y.val / 2) (hT : RuleSpec toks src N fN y) :
    AltSpec toks src seeds pos (boolFn op) y
      (fun n => (cx (specSrc src) (specToks toks) pos.val n (boolAlt N k)).bind (chooseNext 0
        ((cx (specSrc src) (specToks toks) pos.val n (passAlt N)).bind (chooseNext 1 (some .fail))))) f
      (ActQ (specSrc src) (specToks toks) R pos.val) := by
  intro s hg hml hm hms
  unfold boolFn
  unfold parser.expression.bool_op
  rw [hop]
  step with hT seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le _ _ N _ _ hf _ g6) (Q := fun _ _ => True)
    (fun _ _ _ => trivial)
  have hmono := cx_mono (specSrc src) (specToks toks) pos.val (boolAlt N k)
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      refine ⟨g1, g2, trivial, trivial, trivial, agree_first ?_ (by simp)⟩
      cases e <;> exact exit_ref _ _ _ _ _ _ hAA (by simp [resErr])
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      refine ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, agree_next hmono ?_ (agree_last ?_)⟩
      · exact exit_ref _ _ _ _ _ _ (Q := fun _ _ => True) hAA (by simp)
      · exact exit_ref _ _ _ _ _ _ hAA (by simp)
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      have hlast : ∀ {s' : Parser}, Grow s1 s' →
          Agree (fun n => (cx (specSrc src) (specToks toks) pos.val n (passAlt N)).bind
            (chooseNext 1 (some .fail))) f (ActQ (specSrc src) (specToks toks) R pos.val (viewOf s'))
            (viewOf s').Big (.Ok (some first)) := by
        intro s' hs
        exact agree_last ⟨.seq [.val (.node av)], lift_ref_ev _ _ N [] [] _ _ _ hev
          (eventually_const (fun _ => rfl)), ⟨av, hpass _ _, hmv.grow hs.2⟩⟩
      have ⟨g31, g32, g33⟩ := g3
      step with hsb as ⟨w, hw⟩
      subst hw
      obtain ⟨tk, b, htk, hb⟩ := bool_separator_test toks s1 first.«end» w g1
      simp only [htk, hb, bind_ok]
      cases b
      · have hnone : tokThen k fN src s1 first.«end» y = ok (.Ok none, s1) := by
          rw [← hsep]
          unfold parser.separated_item
          simp [htk, hb, no_match]
        have hitem := tok_then_alt toks src seeds k N fN first.«end» y f hk hne he hf
          (SeedsFit.later hfit (by scalar_tac)) hT s1 g1 (by rw [g2.1]; exact hml) g5 g7
        rw [hnone] at hitem
        simp only [WP.spec_ok, WP.uncurry'] at hitem
        obtain ⟨_, _, _, _, _, hfail⟩ := hitem
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        refine ⟨g1, g2, g3, g4, ⟨g5, g7⟩, agree_next hmono ?_ (hlast (Grow.refl _))⟩
        exact lift_ref_ev _ _ _ _ _ _ _ _ hev (plus_fail src toks k N _ _ _
          (iterAns_fail (StepF src toks k N) hfail))
      simp only [↓reduceIte]
      step with first_item_content as ⟨q0, hq0, hq0i⟩
      obtain ⟨items0, e0⟩ := q0
      simp only [] at hq0 hq0i
      subst hq0
      step with repeat_separated_step toks src seeds hr w (tokThen k fN) k N y f first.«end» hsep
        (fun e he' => tok_then_alt toks src seeds k N fN e y f hk hne he hf
          (SeedsFit.later hfit (by scalar_tac)) hT) s1 ⟨items0, first.«end»⟩ [] (Nat.le_refl _)
        (by unfold SeqOk; simp only [hq0i]; exact ⟨g32, by simp⟩) g4 g1 (by rw [g2.1]; exact hml) g5 g7 as
        ⟨r2, s2, b1, b2, b3⟩
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          subst_vars
          refine ⟨b1, g2.trans b2, trivial, trivial, trivial, agree_first ?_ (by simp)⟩
          cases e with
          | InvalidSyntax o => exact lift_ref _ _ _ _ _ _ _ _ _ hev (plus_error src toks k N _ _ b3)
          | TooDeep o => exact lift_ref _ _ _ _ _ _ _ _ _ hev (plus_none src toks k N _ _ _ b3)
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ := b3
        simp only [] at c1 c2 c3 c6 c8
        simp only []
        split
        · rename_i hlt
          simp only [WP.spec_ok]
          have hids : ids = [] := by
            by_contra hne'
            have := List.length_pos_of_ne_nil hne'
            have e : val1.items.val.length = 1 + ids.length := by rw [c6, hq0i]; simp [Nat.add_comm]
            have hl : val1.items.len.val = val1.items.val.length := by simp
            scalar_tac
          have hacc : acc' = [] := (Collects.nil_iff c7).mp hids
          subst hacc
          refine ⟨b1, g2.trans b2, g3.mono b2, g4, ⟨c4, c5⟩, agree_next hmono ?_ (hlast b2)⟩
          exact lift_ref_ev _ _ _ _ _ _ _ _ hev (plus_fail src toks k N _ _ _ (by simpa using c8))
        · rename_i hge
          have e : val1.items.val.length = 1 + ids.length := by rw [c6, hq0i]; simp [Nat.add_comm]
          have hl : val1.items.len.val = val1.items.val.length := by simp
          have hids : ids ≠ [] := by
            intro h
            subst h
            rw [List.length_nil] at e
            scalar_tac
          obtain ⟨a', rest, hacc⟩ : ∃ a' rest, acc' = a' :: rest := by
            cases acc' with
            | nil => exact absurd ((Collects.nil_iff c7).mpr rfl) hids
            | cons a rest => exact ⟨a, rest, rfl⟩
          subst hacc
          have hlt2 := c9 hids
          step with add_list_content toks s2 (alloc.vec.Vec.deref val1.items) b1 hr as ⟨r3, s3, d1, d2, dm, de, dc⟩
          step as ⟨cf2, hcf2⟩
          cases cf2 with
          | Break residual =>
            cases residual with
            | Ok y => exact nomatch y
            | Err e =>
              simp only [unbranch] at hcf2
              subst hcf2
              step*
              subst_vars
              obtain ⟨rfl, hbig⟩ := de _ rfl
              exact ⟨d1, g2.trans (b2.trans d2), trivial, trivial, trivial, hbig⟩
          | Continue nl =>
            simp only [unbranch] at hcf2
            subst hcf2
            simp only []
            obtain ⟨hv3, hs3, hl3⟩ := dc nl rfl
            have hlt3 : pos.val < val1.«end».val := by scalar_tac
            step with finish_range toks s3 (.Expr (.BoolOp op nl)) pos val1.«end» d1 hr hlt3 c1.1 as
              ⟨r4, s4, f1, f2, f3, f4⟩
            rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
            · exact ⟨f1, g2.trans (b2.trans (d2.trans f2)), trivial, trivial, trivial, hlen⟩
            · obtain ⟨hs0, hs1, hs2⟩ := c3
              have hsub : (viewOf s2).Sub (viewOf s4) := d2.2.trans f2.2
              have hL : (alloc.vec.Vec.deref val1.items).val = first.value :: ids := by
                simp [alloc.vec.Vec.deref, c6, hq0i]
              obtain ⟨K, hK⟩ := Collects.mapM_cons (hmv.grow (b2.2.trans d2.2)) (c7.grow d2.2)
              refine ⟨f1, g2.trans (b2.trans (d2.trans f2)), ⟨by scalar_tac, c1.1, by
                rw [viewOf_nodes hn]; simp [hid]⟩, ⟨hs0, hs1, hs2⟩,
                ⟨by rw [f3, dm]; exact MemoCorrect.grow c4 hsub, by rw [f3, dm]; exact c5⟩,
                agree_first ?_ (by simp)⟩
              refine ⟨.seq [.val (.node av), .list (a' :: rest)],
                lift_ref_ev _ _ _ _ _ _ _ _ hev (plus_ok src toks k N _ _ _ a' rest c8),
                ⟨.boolOp op (av :: Spec.seconds (a' :: rest)) (Spec.extra (specToks toks) pos.val val1.«end».val),
                  hact _ _ _, ?_⟩⟩
              rw [extra_range toks pos.val val1.«end».val hpl hel hs0 hs2, hn]
              refine boolop_means (viewOf s3) id op nl (first.value :: ids) _ _ K hid ?_ hK
              have hlists : (viewOf s3).lists = (viewOf s2).lists ++ ↑val1.items.deref := by rw [hv3]
              rw [hlists, hs3, hl3, hL]
              exact slice_append _ _

theorem parse_conjunction_eq : expression.parse_conjunction = viaDescend expression.conjunction_raw := by
  funext src s pos x
  unfold expression.parse_conjunction viaDescend
  rfl

theorem conjunction_raw_eq : expression.conjunction_raw = boolFn .And := by
  funext src s pos x
  unfold expression.conjunction_raw boolFn
  rfl

theorem conjunction_body : Spec.pythonGrammar.body .conjunction =
    .choice ([boolAlt .inversion .KwAnd] ++ [passAlt .inversion]) := rfl

theorem conjunction_not_leftRec : Spec.pythonGrammar.leftRec .conjunction = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem conjunction_actions (toks : List Spec.Tok) :
    (∀ p q a items, Spec.pythonGrammar.action src toks .conjunction p q
      (.alt 0 (.seq [.val (.node a), .list items])) =
        .node (.boolOp .And (a :: Spec.seconds items) (Spec.extra toks p q))) ∧
    (∀ p q v, Spec.pythonGrammar.action src toks .conjunction p q (.alt 1 (.seq [.val (.node v)])) = .node v) := by
  refine ⟨fun p q a items => ?_, fun p q v => ?_⟩
  · simp [grammar_action, Spec.spineAction, Spec.boolAction]
  · simp [grammar_action, Spec.spineAction, Spec.boolAction, Spec.passOn]

theorem conjunction_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hI : RuleSpec toks src .inversion expression.parse_inversion x) :
    RawSpec toks src .conjunction expression.conjunction_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [conjunction_raw_eq]
  have hop : ∀ src s pos x, parser.expression.bool_operand src s pos x .And =
      expression.parse_inversion src s pos x := by
    intro src s pos x
    unfold parser.expression.bool_operand
    rfl
  by_cases hx : x.val = 0
  · exact raw_zero toks src seeds _ _ x pos s hx hg
      (bool_op_zero .And expression.parse_inversion hop src s pos x
        (by rw [parse_inversion_eq]; exact viaDescend_zero _ src s pos x hx))
  · refine raw_of_alt toks src seeds .conjunction _ x pos s _ (fun n => ?_) hg hml hm hms
      (bool_op_alt toks src seeds .conjunction .inversion .And .AndInversion expression.parse_inversion .KwAnd pos x _ hop
        (by simp [parser.expression.bool_separator])
        (fun src s pos x => by
          unfold parser.separated_item tokThen
          simp [parser.separator])
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp)
        (fun q a items => (conjunction_actions _).1 pos.val q a items)
        (fun q v => (conjunction_actions _).2 pos.val q v)
        (SeedsFit.lower hfit (by decide)) he hr hp (by scalar_tac) hI)
    rw [chain_run _ _ .conjunction pos.val [boolAlt .inversion .KwAnd] (passAlt .inversion)
      (conjunction_not_leftRec) (conjunction_body) n]
    rfl

theorem parse_conjunction_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hI : ∀ c, c.val + 1 = b.val → RuleSpec toks src .inversion expression.parse_inversion c) :
    RuleSpec toks src .conjunction expression.parse_conjunction b := by
  rw [parse_conjunction_eq]
  exact desc_rule_step toks src .conjunction expression.conjunction_raw b
    (fun c hc => conjunction_raw_step toks src hr c (hI c hc))

theorem parse_disjunction_eq : expression.parse_disjunction = viaDescend (memoBody .Disjunction) := by
  funext src s pos x
  unfold expression.parse_disjunction viaDescend memoBody
  rfl

theorem disjunction_raw_eq : expression.disjunction_raw = boolFn .Or := by
  funext src s pos x
  unfold expression.disjunction_raw boolFn
  rfl

theorem disjunction_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .Disjunction = expression.disjunction_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem disjunction_body : Spec.pythonGrammar.body .disjunction =
    .choice ([boolAlt .conjunction .KwOr] ++ [passAlt .conjunction]) := rfl

theorem disjunction_not_leftRec : Spec.pythonGrammar.leftRec .disjunction = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem disjunction_actions (toks : List Spec.Tok) :
    (∀ p q a items, Spec.pythonGrammar.action src toks .disjunction p q
      (.alt 0 (.seq [.val (.node a), .list items])) =
        .node (.boolOp .Or (a :: Spec.seconds items) (Spec.extra toks p q))) ∧
    (∀ p q v, Spec.pythonGrammar.action src toks .disjunction p q (.alt 1 (.seq [.val (.node v)])) = .node v) := by
  refine ⟨fun p q a items => ?_, fun p q v => ?_⟩
  · simp [grammar_action, Spec.spineAction, Spec.boolAction]
  · simp [grammar_action, Spec.spineAction, Spec.boolAction, Spec.passOn]

theorem disjunction_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hI : RuleSpec toks src .conjunction expression.parse_conjunction x) :
    RawSpec toks src .disjunction expression.disjunction_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [disjunction_raw_eq]
  have hop : ∀ src s pos x, parser.expression.bool_operand src s pos x .Or =
      expression.parse_conjunction src s pos x := by
    intro src s pos x
    unfold parser.expression.bool_operand
    rfl
  by_cases hx : x.val = 0
  · exact raw_zero toks src seeds _ _ x pos s hx hg
      (bool_op_zero .Or expression.parse_conjunction hop src s pos x
        (by rw [parse_conjunction_eq]; exact viaDescend_zero _ src s pos x hx))
  · refine raw_of_alt toks src seeds .disjunction _ x pos s _ (fun n => ?_) hg hml hm hms
      (bool_op_alt toks src seeds .disjunction .conjunction .Or .OrConjunction expression.parse_conjunction .KwOr pos x _ hop
        (by simp [parser.expression.bool_separator])
        (fun src s pos x => by
          unfold parser.separated_item tokThen
          simp [parser.separator])
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp)
        (fun q a items => (disjunction_actions _).1 pos.val q a items)
        (fun q v => (disjunction_actions _).2 pos.val q v)
        (SeedsFit.lower hfit (by decide)) he hr hp (by scalar_tac) hI)
    rw [chain_run _ _ .disjunction pos.val [boolAlt .conjunction .KwOr] (passAlt .conjunction)
      (disjunction_not_leftRec) (disjunction_body) n]
    rfl

theorem parse_disjunction_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hI : ∀ c, c.val + 1 = b.val → RuleSpec toks src .conjunction expression.parse_conjunction c) :
    RuleSpec toks src .disjunction expression.parse_disjunction b := by
  rw [parse_disjunction_eq]
  exact memo_rule_step toks src .Disjunction expression.disjunction_raw disjunction_dispatch_eq b
    (fun c hc => disjunction_raw_step toks src hr c (hI c hc))

end seedbed_python.parser
