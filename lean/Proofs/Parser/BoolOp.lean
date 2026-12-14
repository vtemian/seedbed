import Proofs.Parser.Repeat
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem boolop_means (l : View) (id : tree.NodeId) (op : tree.BoolOperator) (nl : tree.NodeList)
    (ids : List tree.NodeId) (vs : List Spec.Node) (range : text.TextRange) (k : Nat)
    (hid : id.val = l.nodes.length) (hs : slice l.lists nl.start.val nl.len.val = some ids)
    (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Expr (.BoolOp op nl), range⟩) id (.boolOp op vs (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Expr (.BoolOp op nl), range⟩], l.lists, l.ops, l.olists⟩ k) = some vs :=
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

theorem bool_op_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R N : Spec.Rule) (op : tree.BoolOperator) (which : Separated) (fN : RuleFn) (k : token.TokenKind)
    (pos y : Usize) (f : Nat)
    (hop : ∀ src s pos x, parser.expression.bool_operand src s pos x op = fN src s pos x)
    (hsb : parser.expression.bool_separator op ⦃ w => w = which ⦄)
    (hsep : ∀ src s pos x, parser.separated_item src s pos x which = tokThen k fN src s pos x)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k) (hne : k ≠ .EndOfFile)
    (hact : ∀ q a items, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q
      (.alt 0 (.seq [.val (.node a), .list items])) =
        .node (.boolOp op (a :: Spec.seconds items) (Spec.extra (specToks toks) pos.val q)))
    (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hf : f ≤ y.val / 2) (hT : RuleSpec st toks src N fN y) :
    AltSpec st toks src seeds pos (boolFn op) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (boolAlt N k)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold boolFn
  unfold parser.expression.bool_op
  rw [hop]
  step with hT seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ N _ _ hf _ g6) (Q := fun _ _ => True)
    (fun _ _ _ => trivial)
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
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases e <;> exact exit_ref st _ _ _ _ _ _ hAA (by simp [resErr])
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, exit_ref st _ _ _ _ _ _ hAA (by simp)⟩
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      obtain ⟨g31, g32, g33⟩ := g3
      step with hsb as ⟨w, hw⟩
      subst hw
      step with first_item_content as ⟨q0, hq0, hq0i⟩
      obtain ⟨items0, e0⟩ := q0
      simp only [] at hq0 hq0i
      subst hq0
      step with repeat_separated_step st toks src seeds hr w (tokThen k fN) k N y f first.«end» hsep
        (fun e he' => tok_then_alt st toks src seeds k N fN e y f hk hne he hf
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
          refine ⟨b1, g2.trans b2, trivial, trivial, trivial, ?_⟩
          cases e with
          | InvalidSyntax o => exact lift_ref st _ _ _ _ _ _ _ _ _ hev (plus_error st src toks k N _ _ b3)
          | TooDeep o => exact lift_ref st _ _ _ _ _ _ _ _ _ hev (plus_none st src toks k N _ _ _ b3)
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ := b3
        simp only [] at c1 c2 c3 c6 c8
        simp only []
        split
        · rename_i hlt
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          have hids : ids = [] := by
            by_contra hne'
            have := List.length_pos_of_ne_nil hne'
            have e : val1.items.val.length = 1 + ids.length := by rw [c6, hq0i]; simp [Nat.add_comm]
            have hl : val1.items.len.val = val1.items.val.length := by simp
            scalar_tac
          have hacc : acc' = [] := (Collects.nil_iff c7).mp hids
          subst hacc
          refine ⟨b1, g2.trans b2, trivial, trivial, ⟨c4, c5⟩, ?_⟩
          exact lift_ref_ev st _ _ _ _ _ _ _ _ hev (plus_fail st src toks k N _ _ _ (by simpa using c8))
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
                .seq [.val (.node av), .list (a' :: rest)],
                lift_ref_ev st _ _ _ _ _ _ _ _ hev (plus_ok st src toks k N _ _ _ a' rest c8),
                ⟨.boolOp op (av :: Spec.seconds (a' :: rest)) (Spec.extra (specToks toks) pos.val val1.«end».val),
                  hact _ _ _, ?_⟩⟩
              rw [extra_range toks pos.val val1.«end».val hpl hel hs0 hs2, hn]
              refine boolop_means (viewOf s3) id op nl (first.value :: ids) _ _ K hid ?_ hK
              have hlists : (viewOf s3).lists = (viewOf s2).lists ++ ↑val1.items.deref := by rw [hv3]
              rw [hlists, hs3, hl3, hL]
              exact slice_append _ _

theorem parse_conjunction_eq : expression.parse_conjunction = viaDescend (memoBody .Conjunction) := by
  funext src s pos x
  unfold expression.parse_conjunction viaDescend memoBody
  rfl

theorem conjunction_raw_eq : expression.conjunction_raw = orElse (boolFn .And) expression.parse_inversion := by
  funext src s pos x
  unfold expression.conjunction_raw orElse boolFn
  rfl

theorem conjunction_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .Conjunction = expression.conjunction_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem conjunction_body (st : Spec.Stubs) : (Spec.grammar st).body .conjunction =
    .choice ([boolAlt .inversion .KwAnd] ++ [passAlt .inversion]) := rfl

theorem conjunction_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .conjunction = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem conjunction_actions (st : Spec.Stubs) (toks : List Spec.Tok) :
    (∀ p q a items, (Spec.grammar st).action src toks .conjunction p q
      (.alt 0 (.seq [.val (.node a), .list items])) =
        .node (.boolOp .And (a :: Spec.seconds items) (Spec.extra toks p q))) ∧
    (∀ p q v, (Spec.grammar st).action src toks .conjunction p q (.alt 1 (.seq [.val (.node v)])) = .node v) := by
  refine ⟨fun p q a items => ?_, fun p q v => ?_⟩
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.boolAction]
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.boolAction, Spec.passOn]

theorem conjunction_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hI : RuleSpec st toks src .inversion expression.parse_inversion x) :
    RawSpec st toks src .conjunction expression.conjunction_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [conjunction_raw_eq]
  have hop : ∀ src s pos x, parser.expression.bool_operand src s pos x .And =
      expression.parse_inversion src s pos x := by
    intro src s pos x
    unfold parser.expression.bool_operand
    rfl
  by_cases hx : x.val = 0
  · exact raw_zero st toks src seeds _ _ x pos s hx hg
      (orElse_zero _ _ src s pos x (bool_op_zero .And expression.parse_inversion hop src s pos x
        (by rw [parse_inversion_eq]; exact viaDescend_zero _ src s pos x hx)))
  · refine raw_of_alt st toks src seeds .conjunction _ x pos s _ (fun n => ?_) hg hml hm hms
      (orElse_spec st toks src seeds pos x (boolFn .And) _ _ _ ((x.val + 1) / 2 - 1) 0 _
        (cx_mono st (specSrc src) (specToks toks) pos.val (boolAlt .inversion .KwAnd))
        (bool_op_alt st toks src seeds .conjunction .inversion .And .AndInversion expression.parse_inversion .KwAnd pos x _ hop
          (by simp [parser.expression.bool_separator])
          (fun src s pos x => by
            unfold parser.separated_item tokThen
            simp [parser.separator])
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp)
          (fun q a items => (conjunction_actions st _).1 pos.val q a items)
          (SeedsFit.lower hfit (by simp [rank])) he hr hp (by scalar_tac) hI)
        (last_spec st toks src seeds pos x _ _ _ 1 _ (pass_alt st toks src seeds .conjunction .inversion 1 _ pos x _
          (fun q v => (conjunction_actions st _).2 pos.val q v)
          (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hI)))
    rw [chain_run st _ _ .conjunction pos.val [boolAlt .inversion .KwAnd] (passAlt .inversion)
      (conjunction_not_leftRec st) (conjunction_body st) n]
    rfl

theorem parse_conjunction_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hI : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .inversion expression.parse_inversion c) :
    RuleSpec st toks src .conjunction expression.parse_conjunction b := by
  rw [parse_conjunction_eq]
  exact memo_rule_step st toks src .Conjunction expression.conjunction_raw conjunction_dispatch_eq b
    (fun c hc => conjunction_raw_step st toks src hr c (hI c hc))

theorem parse_disjunction_eq : expression.parse_disjunction = viaDescend (memoBody .Disjunction) := by
  funext src s pos x
  unfold expression.parse_disjunction viaDescend memoBody
  rfl

theorem disjunction_raw_eq : expression.disjunction_raw = orElse (boolFn .Or) expression.parse_conjunction := by
  funext src s pos x
  unfold expression.disjunction_raw orElse boolFn
  rfl

theorem disjunction_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .Disjunction = expression.disjunction_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem disjunction_body (st : Spec.Stubs) : (Spec.grammar st).body .disjunction =
    .choice ([boolAlt .conjunction .KwOr] ++ [passAlt .conjunction]) := rfl

theorem disjunction_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .disjunction = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem disjunction_actions (st : Spec.Stubs) (toks : List Spec.Tok) :
    (∀ p q a items, (Spec.grammar st).action src toks .disjunction p q
      (.alt 0 (.seq [.val (.node a), .list items])) =
        .node (.boolOp .Or (a :: Spec.seconds items) (Spec.extra toks p q))) ∧
    (∀ p q v, (Spec.grammar st).action src toks .disjunction p q (.alt 1 (.seq [.val (.node v)])) = .node v) := by
  refine ⟨fun p q a items => ?_, fun p q v => ?_⟩
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.boolAction]
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.boolAction, Spec.passOn]

theorem disjunction_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hI : RuleSpec st toks src .conjunction expression.parse_conjunction x) :
    RawSpec st toks src .disjunction expression.disjunction_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [disjunction_raw_eq]
  have hop : ∀ src s pos x, parser.expression.bool_operand src s pos x .Or =
      expression.parse_conjunction src s pos x := by
    intro src s pos x
    unfold parser.expression.bool_operand
    rfl
  by_cases hx : x.val = 0
  · exact raw_zero st toks src seeds _ _ x pos s hx hg
      (orElse_zero _ _ src s pos x (bool_op_zero .Or expression.parse_conjunction hop src s pos x
        (by rw [parse_conjunction_eq]; exact viaDescend_zero _ src s pos x hx)))
  · refine raw_of_alt st toks src seeds .disjunction _ x pos s _ (fun n => ?_) hg hml hm hms
      (orElse_spec st toks src seeds pos x (boolFn .Or) _ _ _ ((x.val + 1) / 2 - 1) 0 _
        (cx_mono st (specSrc src) (specToks toks) pos.val (boolAlt .conjunction .KwOr))
        (bool_op_alt st toks src seeds .disjunction .conjunction .Or .OrConjunction expression.parse_conjunction .KwOr pos x _ hop
          (by simp [parser.expression.bool_separator])
          (fun src s pos x => by
            unfold parser.separated_item tokThen
            simp [parser.separator])
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp)
          (fun q a items => (disjunction_actions st _).1 pos.val q a items)
          (SeedsFit.lower hfit (by simp [rank])) he hr hp (by scalar_tac) hI)
        (last_spec st toks src seeds pos x _ _ _ 1 _ (pass_alt st toks src seeds .disjunction .conjunction 1 _ pos x _
          (fun q v => (disjunction_actions st _).2 pos.val q v)
          (SeedsFit.lower hfit (by simp [rank])) he hp (by scalar_tac) hI)))
    rw [chain_run st _ _ .disjunction pos.val [boolAlt .conjunction .KwOr] (passAlt .conjunction)
      (disjunction_not_leftRec st) (disjunction_body st) n]
    rfl

theorem parse_disjunction_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hI : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .conjunction expression.parse_conjunction c) :
    RuleSpec st toks src .disjunction expression.parse_disjunction b := by
  rw [parse_disjunction_eq]
  exact memo_rule_step st toks src .Disjunction expression.disjunction_raw disjunction_dispatch_eq b
    (fun c hc => disjunction_raw_step st toks src hr c (hI c hc))

end seedbed_python.parser
