import Proofs.Parser.Factor
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable {X : Type} [DecidableEq X] (st : Spec.Stubs X) (src : List Nat) (toks : List Spec.Tok)

macro "assign_unfold" : tactic => `(tactic| simp [Spec.parseRule, Spec.run,
  grammar_body, grammar_leftRec, grammar_action, Spec.spine, Spec.Rule.isStub,
  Spec.Rule.leftRecursive, Spec.Rule.written, Spec.Body.assignment_expression, Spec.Body.rule,
  Spec.exec, Spec.execChoice, Spec.execSeq, Spec.ruleRes, Spec.spineAction,
  Spec.assignmentExpressionAction, Spec.Res.outcome, Spec.seedFor, Spec.Peg.isCut])

macro "assign_close" : tactic => `(tactic| (assign_unfold <;> simp [*] <;> try assign_unfold))

theorem spec_assign_no (n p : Nat)
    (h : Spec.kindAt toks p ≠ some .Name ∨ Spec.kindAt toks (p + 1) ≠ some .ColonEqual) :
    Spec.parseRule (Spec.grammar st) src toks (n + 1) .assignment_expression p = some .noMatch := by
  rcases h with h | h
  · assign_close
  · by_cases h1 : Spec.kindAt toks p = some .Name <;> assign_close

theorem spec_assign_hit (n p : Nat) (h1 : Spec.kindAt toks p = some .Name)
    (h2 : Spec.kindAt toks (p + 1) = some .ColonEqual) (v : Spec.Node) (q : Nat)
    (hres : Spec.run (Spec.grammar st) src toks n (p + 2) .expression = some (.ok (.val (.node v)) q)) :
    Spec.parseRule (Spec.grammar st) src toks (n + 1) .assignment_expression p =
      some (.matched (.node (.namedExpr (.name .Store (Spec.tokSpan toks p)) v
        (Spec.extra toks p q))) q) := by
  assign_close

theorem spec_assign_fail (n p : Nat) (h1 : Spec.kindAt toks p = some .Name)
    (h2 : Spec.kindAt toks (p + 1) = some .ColonEqual)
    (hres : Spec.run (Spec.grammar st) src toks n (p + 2) .expression = some .fail) :
    Spec.parseRule (Spec.grammar st) src toks (n + 1) .assignment_expression p = some .noMatch := by
  assign_close

theorem spec_assign_err (n p : Nat) (h1 : Spec.kindAt toks p = some .Name)
    (h2 : Spec.kindAt toks (p + 1) = some .ColonEqual)
    (hres : Spec.run (Spec.grammar st) src toks n (p + 2) .expression = some .error) :
    Spec.parseRule (Spec.grammar st) src toks (n + 1) .assignment_expression p = some .error := by
  assign_close

theorem spec_assign_none (n p : Nat) (h1 : Spec.kindAt toks p = some .Name)
    (h2 : Spec.kindAt toks (p + 1) = some .ColonEqual)
    (hres : Spec.run (Spec.grammar st) src toks n (p + 2) .expression = none) :
    Spec.parseRule (Spec.grammar st) src toks (n + 1) .assignment_expression p = none := by
  assign_close

theorem ans_lift {r r' : Spec.Rule X} {p p' : Nat} {o o' : Spec.Outcome Spec.Value}
    (hstep : ∀ n, Spec.parseRule (Spec.grammar st) src toks n r' p' = some o →
      Spec.parseRule (Spec.grammar st) src toks (n + 1) r p = some o')
    (h : SpecAns st src toks r' p' o) : SpecAns st src toks r p o' := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀ + 1, fun n hn' => ?_⟩
  obtain ⟨m, rfl, hm⟩ := succ_of_le hn'
  exact hstep m (hn m hm)

end

theorem kind_name (k : token.TokenKind) :
    k.read_discriminant = token.TokenKind.Name.read_discriminant ↔ k = .Name := by
  cases k <;> simp [token.TokenKind.read_discriminant]

theorem kind_colon (k : token.TokenKind) :
    k.read_discriminant = token.TokenKind.ColonEqual.read_discriminant ↔ k = .ColonEqual := by
  cases k <;> simp [token.TokenKind.read_discriminant]

theorem at_kind_spec (s : Parser) (pos : Usize) (k : token.TokenKind)
    (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k) :
    parser.«at» s pos k ⦃ b => b = true ↔
      ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = k ⦄ := by
  unfold parser.«at»
  dsimp only
  split
  · rename_i hlt
    step*
    subst_vars
    simp only [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, WP.spec_ok, decide_eq_true_eq, hk]
    exact ⟨fun h => ⟨by scalar_tac, h⟩, fun ⟨_, h⟩ => h⟩
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists]
    intro h
    scalar_tac

theorem store_name_exact (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hr : Room toks) (h : pos.val < s.tokens.val.length) :
    action.store_name s pos ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok id ∧
        id.val = s.arena.nodes.val.length ∧
        viewOf s' = (viewOf s).push ⟨.Expr (.Name (s.tokens.val[pos.val]).range .Store),
          (s.tokens.val[pos.val]).range⟩) ⦄ := by
  unfold action.store_name action.add_name action.node_range
  step as ⟨i, hi⟩
  step with start_offset_exact s pos h as ⟨a, ha⟩
  step with end_offset_next s pos i h hi as ⟨c, hc⟩
  step with tree_push_spec s.arena _ hr.1 as ⟨r, t', hp⟩
  have hq := push_post toks s _ hg r t' hp
  rcases hp with ⟨rfl, rfl, hgt⟩ | ⟨id, rfl, hid, hv⟩
  · exact ⟨hq.1, hq.2.1, Or.inl ⟨rfl, Or.inl hgt⟩⟩
  · refine ⟨hq.1, hq.2.1, Or.inr ⟨id, rfl, hid, ?_⟩⟩
    show treeView t' = _
    rw [hv, ha, hc]
    rfl

theorem named_means (l : View) (tid vid id : tree.NodeId) (trange range : text.TextRange)
    (v : Spec.Node) (htid : tid.val = l.nodes.length) (hid : id.val = l.nodes.length + 1)
    (hv : Means l vid v) :
    Means ((l.push ⟨.Expr (.Name trange .Store), trange⟩).push ⟨.Expr (.NamedExpr tid vid), range⟩) id
      (.namedExpr (.name .Store (specSpan trange)) v (specSpan range)) := by
  obtain ⟨k, hk⟩ := hv
  have hv' := meaning_le_gen ((View.Sub.push l ⟨.Expr (.Name trange .Store), trange⟩).trans
    (View.Sub.push _ ⟨.Expr (.NamedExpr tid vid), range⟩)) k (k + 1) (Nat.le_succ k) vid v hk
  refine ⟨k + 2, ?_⟩
  have e1 : ((l.push ⟨.Expr (.Name trange .Store), trange⟩).push
      ⟨.Expr (.NamedExpr tid vid), range⟩).nodes[l.nodes.length + 1]? =
      some ⟨.Expr (.NamedExpr tid vid), range⟩ := by simp [View.push]
  have e2 : ((l.push ⟨.Expr (.Name trange .Store), trange⟩).push
      ⟨.Expr (.NamedExpr tid vid), range⟩).nodes[l.nodes.length]? =
      some ⟨.Expr (.Name trange .Store), trange⟩ := by simp [View.push]
  have ht' : meaning ((l.push ⟨.Expr (.Name trange .Store), trange⟩).push
      ⟨.Expr (.NamedExpr tid vid), range⟩) (k + 1) tid = some (.name .Store (specSpan trange)) := by
    unfold meaning
    simp only [htid, e2]
  unfold meaning
  simp only [hid, e1, ht', hv']
  rfl

theorem tokSpan_spec (toks : alloc.vec.Vec token.Token) (p : Nat) (hp : p < toks.val.length) :
    Spec.tokSpan (specToks toks) p = specSpan (toks.val[p]).range := by
  simp [Spec.tokSpan, specToks, specTok, specSpan, hp]

theorem parse_assignment_expression_step {X : Type} [DecidableEq X] (st : Spec.Stubs X)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .expression expression.parse_expression c) :
    RuleSpec st toks src .assignment_expression expression.parse_assignment_expression b := by
  intro seeds s pos he hfit hg hp hml hm hms
  have ht := hg.1
  unfold expression.parse_assignment_expression
  step with descend_full as ⟨r0, hr0⟩
  step as ⟨cf, hcf⟩
  rcases hr0 with ⟨x, rfl, hx⟩ | ⟨hb0, o, rfl⟩
  · cases cf with
    | Break e => cases e with
      | Ok y => exact nomatch y
      | Err e => simp [unbranch] at hcf
    | Continue y =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      simp only []
      step with at_kind_spec s pos .Name kind_name as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hk⟩ := hbb.mp hb
        have hk' := kindAt_of_at toks s pos.val _ ht hlt hk
        step as ⟨i, hi⟩
        step with at_kind_spec s i .ColonEqual kind_colon as ⟨bb2, hbb2⟩
        split
        · rename_i hb2
          obtain ⟨hlt2, hk2⟩ := hbb2.mp hb2
          have hk2' := kindAt_of_at toks s i.val _ ht hlt2 hk2
          rw [hi] at hk2'
          step as ⟨i1, hi1⟩
          step with hE _ hx seeds s i1 he (SeedsFit.later hfit (by scalar_tac)) hg
            (by have h := next_lt_at he ht hlt2 hk2 (by simp); scalar_tac) hml hm hms as ⟨r1, s1, h1⟩
          obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
          have hi1' : i1.val = pos.val + 2 := by scalar_tac
          step as ⟨cf1, hcf1⟩
          cases cf1 with
          | Continue val1 =>
            simp only [unbranch] at hcf1
            subst hcf1
            cases val1 with
            | none =>
              simp only []
              step*
              subst_vars
              refine ⟨g1, g2, trivial, trivial, g5, ?_, g7⟩
              rw [hi1'] at g6
              exact ans_lift st _ _ (fun n h => spec_assign_fail st _ _ n _ hk' hk2'
                (run_of_parseRule h)) g6
            | some value =>
              simp only []
              have ht1 : s1.tokens = toks := g1.1
              step with store_name_exact toks s1 pos g1 hr (by rw [ht1, ← ht]; exact hlt) as
                ⟨r2, s2, k1, k2, k3, k4⟩
              have hm2 : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val := by
                rw [k3]; exact MemoCorrect.grow g5 k2.2
              rcases k4 with ⟨rfl, hlen⟩ | ⟨tid, rfl, htid, hn2⟩
              · step*
                all_goals first
                  | (simp_all [unbranch]; done)
                  | (cases residual with
                     | Ok y => exact nomatch y
                     | Err e =>
                       subst_vars
                       refine ⟨k1, g2.trans k2, trivial, trivial, trivial, ?_, trivial⟩
                       cases e <;> simp_all [Agrees, resErr, unbranch, View.Big, viewOf, treeView])
              · step as ⟨cf2, hcf2⟩
                simp only [unbranch] at hcf2
                cases cf2 with
                | Break residual =>
                  cases residual with
                  | Ok y => exact nomatch y
                  | Err e => cases hcf2
                | Continue val2 =>
                  simp only [core.result.Result.Ok.injEq] at hcf2
                  subst hcf2
                  simp only []
                  have hlt3 : pos.val < value.«end».val := by have := g3.1; scalar_tac
                  step with finish_range toks s2 _ pos value.«end» k1 hr hlt3 g3.2.1 as
                    ⟨r3, s3, f1, f2, f3, f4⟩
                  have hm3 : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s3)
                      s3.memo.val := by
                    rw [f3]; exact hm2.grow f2.2
                  have hms3 : MemoSolid toks s3.memo.val := by rw [f3, k3]; exact g7
                  rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn3⟩
                  · exact ⟨f1, g2.trans (k2.trans f2), trivial, trivial, trivial, hlen, trivial⟩
                  · obtain ⟨v, hsa, hmv⟩ := g6
                    obtain ⟨hs0, hs1, hs2⟩ := g4
                    refine ⟨f1, g2.trans (k2.trans f2), ⟨by scalar_tac, g3.2.1, by rw [viewOf_nodes hn3]; simp [hid]⟩,
                      ⟨hs0, hs1, hs2⟩, hm3, ⟨.namedExpr (.name .Store (Spec.tokSpan (specToks toks) pos.val)) v
                        (Spec.extra (specToks toks) pos.val value.«end».val), ?_, ?_⟩, hms3⟩
                    · rw [hi1'] at hsa
                      exact ans_lift st _ _ (fun n h => spec_assign_hit st _ _ n _ hk' hk2' v _
                        (run_of_parseRule h)) hsa
                    · rw [extra_range toks pos.val value.«end».val hpl hel hs0 hs2,
                        tokSpan_spec toks pos.val hpl, hn3, hn2]
                      have hrng : (s1.tokens.val[pos.val]'(by rw [ht1]; exact hpl)).range =
                          (toks.val[pos.val]).range := by simp only [ht1]
                      rw [hrng]
                      exact named_means (viewOf s1) _ _ _ _ _ _ htid (by rw [hid, viewOf_nodes hn2]; simp; rfl)
                        hmv
          | Break residual =>
            cases residual with
            | Ok y => exact nomatch y
            | Err e =>
              simp only [unbranch] at hcf1
              subst hcf1
              step*
              subst_vars
              refine ⟨g1, g2, trivial, trivial, g5, ?_, g7⟩
              rw [hi1'] at g6
              cases e with
              | InvalidSyntax =>
                exact ans_lift st _ _ (fun n h => spec_assign_err st _ _ n _ hk' hk2'
                  (run_of_parseRule h)) g6
              | TooLarge => exact g6
              | TooDeep o =>
                exact parseRule_none_le st _ _ (by scalar_tac)
                  (spec_assign_none st _ _ (x.val / 2) _ hk' hk2' (run_none_of_parseRule g6))
        · rename_i hb2
          have hn : Spec.kindAt (specToks toks) (pos.val + 1) ≠ some .ColonEqual := by
            have := kindAt_of_not_at toks s i.val _ ht (fun h => hb2 (hbb2.mpr h))
            rw [hi] at this
            exact this
          step*
          subst_vars
          refine ⟨hg, Grow.refl s, trivial, trivial, hm, ?_, hms⟩
          exact SpecAns.of_fuel (spec_assign_no st _ _ 0 _ (Or.inr hn))
      · rename_i hb
        have hn := kindAt_of_not_at toks s pos.val _ ht (fun h => hb (hbb.mpr h))
        step*
        subst_vars
        refine ⟨hg, Grow.refl s, trivial, trivial, hm, ?_, hms⟩
        exact SpecAns.of_fuel (spec_assign_no st _ _ 0 _ (Or.inl hn))
  · cases cf with
    | Continue y => simp [unbranch] at hcf
    | Break e =>
      cases e with
      | Ok y => exact nomatch y
      | Err e =>
        simp [unbranch] at hcf
        subst hcf
        step*
        subst r1_post
        refine ⟨hg, Grow.refl s, trivial, trivial, trivial, ?_, trivial⟩
        simp only [resErr, Agrees, hb0, Nat.zero_div]
        exact parseRule_zero st _ _ _ _

end seedbed_python.parser
