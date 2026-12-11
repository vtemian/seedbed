import Proofs.Parser.Helpers
import Proofs.Parser.Bridge
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem spec_pass_stmt {X : Type} [DecidableEq X] (st : Spec.Stubs X) (src : List Nat)
    (toks : List Spec.Tok) (n p : Nat) :
    Spec.parseRule (Spec.grammar st) src toks (n + 1) .pass_stmt p =
      some (if Spec.kindAt toks p = some .KwPass
        then .matched (.node (.pass (Spec.extra toks p (p + 1)))) (p + 1) else .noMatch) := by
  by_cases h : Spec.kindAt toks p = some .KwPass <;>
    simp [Spec.parseRule, Spec.run, Spec.grammar, Spec.spine, Spec.Rule.written, Spec.Rule.isStub,
      Spec.Rule.leftRecursive, Spec.Body.pass_stmt, Spec.Body.rule, Spec.exec, Spec.execChoice,
      Spec.execSeq, Spec.ruleRes, Spec.spineAction, Spec.passAction, Spec.Res.outcome,
      h]

theorem kind_pass_iff (k : token.TokenKind) :
    k.read_discriminant = token.TokenKind.KwPass.read_discriminant ↔ k = .KwPass := by
  cases k <;> simp [token.TokenKind.read_discriminant]

theorem at_pass_spec (s : Parser) (pos : Usize) :
    parser.«at» s pos .KwPass ⦃ b => b = true ↔
      ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = .KwPass ⦄ := by
  unfold parser.«at»
  dsimp only
  split
  · rename_i hlt
    step*
    subst_vars
    simp only [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, WP.spec_ok, decide_eq_true_eq,
      kind_pass_iff]
    constructor
    · intro h
      exact ⟨by scalar_tac, h⟩
    · intro ⟨_, h⟩
      exact h
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists]
    intro h
    scalar_tac

theorem descend_exact (s : Parser) (pos : Usize) (budget : Usize) :
    descend s pos budget ⦃ r => (∃ v, r = .Ok v) ∨ (budget.val = 0 ∧ ∃ o, r = .Err (.TooDeep o)) ⦄ := by
  unfold descend
  split
  · step*
  · step*

theorem start_offset_exact (s : Parser) (pos : Usize) (h : pos.val < s.tokens.val.length) :
    start_offset s pos ⦃ v => v = (s.tokens.val[pos.val]).range.start ⦄ := by
  unfold start_offset
  dsimp only
  split
  · step*
  · scalar_tac

theorem end_offset_next (s : Parser) (pos e : Usize) (h : pos.val < s.tokens.val.length)
    (he : e.val = pos.val + 1) :
    end_offset s pos e ⦃ v => v = (s.tokens.val[pos.val]).range.«end» ⦄ := by
  unfold end_offset
  split
  · dsimp only
    split
    · step*
    · scalar_tac
  · scalar_tac

theorem add_node_next (toks : alloc.vec.Vec token.Token) (s : Parser) (kind : tree.NodeKind)
    (pos e : Usize) (hg : Good toks s) (hr : Room toks) (h : pos.val < s.tokens.val.length)
    (he : e.val = pos.val + 1) :
    action.add_node s kind pos e ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      ((r = .Err .TooLarge ∧ U32.max < s'.nodes.val.length) ∨ ∃ id, r = .Ok id ∧ id.val = s.nodes.val.length ∧
        s'.nodes.val = s.nodes.val ++ [⟨kind, (s.tokens.val[pos.val]).range⟩]) ⦄ := by
  unfold action.add_node
  step with start_offset_exact s pos h as ⟨a, ha⟩
  step with end_offset_next s pos e h he as ⟨c, hc⟩
  step as ⟨r, hr1, hr2⟩
  cases r with
  | Ok index =>
    simp only []
    have hle : s.nodes.len.val ≤ U32.max := by
      by_contra hc'
      have h2 := hr2 (by scalar_tac)
      cases h2
    obtain ⟨x, hx, hxv⟩ := hr1 hle
    injection hx with hx
    subst hx
    step as ⟨v, hv⟩
    refine ⟨Good.more hg rfl rfl (by rw [hv]; simp), ⟨rfl, by rw [hv]; exact List.prefix_append _ _⟩,
      Or.inr ⟨index, rfl, by scalar_tac, ?_⟩⟩
    rw [hv, ha, hc]
  | Err e =>
    simp only [WP.spec_ok]
    have hgt : U32.max < s.nodes.val.length := by
      by_contra hc'
      obtain ⟨x, hx, _⟩ := hr1 (by scalar_tac)
      cases hx
    exact ⟨hg, Grow.refl s, rfl, Or.inl ⟨rfl, hgt⟩⟩

theorem kindAt_specToks (toks : alloc.vec.Vec token.Token) (p : Nat) :
    Spec.kindAt (specToks toks) p = (toks.val[p]?).map (fun t => t.kind) := by
  simp only [Spec.kindAt, specToks, List.getElem?_map, Option.map_map]
  rfl

theorem pass_means (l nodes : List tree.Node) (id : tree.NodeId) (range : text.TextRange)
    (hid : id.val = l.length) (hn : nodes = l ++ [⟨tree.NodeKind.Pass, range⟩]) :
    Means nodes id (.pass (specSpan range)) := by
  refine ⟨1, ?_⟩
  subst hn
  simp [meaning, hid]

theorem extra_pass (toks : alloc.vec.Vec token.Token) (p : Nat) (hp : p < toks.val.length)
    (hk : (toks.val[p]).kind = .KwPass) :
    Spec.extra (specToks toks) p (p + 1) = specSpan (toks.val[p]).range := by
  have hq : (specToks toks)[p]? = some (specTok toks.val[p]) := by
    simp [specToks, hp]
  rw [Spec.extra_of_solid hq (by simp [specTok, hk, Spec.isLayoutKind])]
  simp [Spec.startOf, specToks, specTok, specSpan, hp]

theorem pass_ans {X : Type} [DecidableEq X] (st : Spec.Stubs X) (src : List Nat)
    (toks : List Spec.Tok) (p : Nat) :
    SpecAns st src toks .pass_stmt p (if Spec.kindAt toks p = some .KwPass
      then .matched (.node (.pass (Spec.extra toks p (p + 1)))) (p + 1) else .noMatch) :=
  SpecAns.of_fuel (spec_pass_stmt st src toks 0 p)

theorem parse_pass_stmt_spec {X : Type} [DecidableEq X] (st : Spec.Stubs X)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser) (pos b : Usize)
    (seeds : Seeds) (hg : Good toks s) (hr : Room toks)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds s.nodes.val s.memo.val) :
    statement.parse_pass_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds s'.nodes.val s'.memo.val ∧
      Agrees st (specSrc src) (specToks toks) .pass_stmt pos.val (b.val / 2) s'.nodes.val r ⦄ := by
  have ht := hg.1
  unfold statement.parse_pass_stmt
  step with descend_exact as ⟨r, hr0⟩
  step as ⟨cf, hcf⟩
  rcases hr0 with ⟨v, rfl⟩ | ⟨hb0, o, rfl⟩
  · cases cf with
    | Break e => cases e with
      | Ok x => exact nomatch x
      | Err e => simp [unbranch] at hcf
    | Continue x =>
      simp only []
      step with at_pass_spec s pos as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hk⟩ := hbb.mp hb
        step as ⟨i, hi⟩
        unfold action.finish
        step with add_node_next toks s tree.NodeKind.Pass pos i hg hr hlt hi as ⟨r2, s2, g1, g2, g3, g4⟩
        have hm2 : MemoCorrect st (specSrc src) (specToks toks) seeds s2.nodes.val s2.memo.val := by
          rw [g3]; exact hm.grow g2.2
        rcases g4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hn⟩
        · step*
          all_goals first
            | (simp_all [unbranch]; done)
            | (refine ⟨g1, g2, g3, hm2, ?_⟩
               cases residual with
               | Ok x => exact nomatch x
               | Err e =>
                 have hc := ‹cf = core.ops.control_flow.ControlFlow.Break _›
                 subst hc
                 simp only [unbranch, core.result.Result.Err.injEq] at cf_post
                 subst cf_post
                 subst r1_post
                 simpa [Agrees, resErr] using hlen)
        · have hlt' : pos.val < toks.val.length := by rw [← ht]; exact hlt
          have hk2 : (toks.val[pos.val]).kind = .KwPass := by simp only [← ht]; exact hk
          have hk' : Spec.kindAt (specToks toks) pos.val = some .KwPass := by
            rw [kindAt_specToks]
            simp [hlt', hk2]
          step*
          all_goals first
            | (simp_all [unbranch]; done)
            | (have hc := ‹cf = core.ops.control_flow.ControlFlow.Break _›
               subst hc
               cases ‹core.result.Result Never error.ParseError› with
               | Ok x => exact nomatch x
               | Err e => simp [unbranch] at cf_post)
            | (refine ⟨g1, g2, g3, hm2, ?_⟩
               have hc := ‹cf = core.ops.control_flow.ControlFlow.Continue _›
               subst hc
               simp only [unbranch, core.result.Result.Ok.injEq] at cf_post
               subst cf_post
               subst r1_post
               have ha := pass_ans st (specSrc src) (specToks toks) pos.val
               simp only [hk', ↓reduceIte] at ha
               refine ⟨.pass (Spec.extra (specToks toks) pos.val (pos.val + 1)), ?_, ?_⟩
               · rw [hi]; exact ha
               · rw [extra_pass toks pos.val hlt' hk2]
                 subst ht
                 exact pass_means _ _ _ _ hid hn)
      · rename_i hb
        step*
        refine ⟨hg, Grow.refl s, ?_⟩
        refine ⟨hm, ?_⟩
        have hk' : Spec.kindAt (specToks toks) pos.val ≠ some .KwPass := by
          rw [kindAt_specToks]
          intro h
          apply hb
          apply hbb.mpr
          simp only [← ht, Option.map_eq_some_iff] at h
          obtain ⟨t, ht1, ht2⟩ := h
          have hl : pos.val < s.tokens.val.length := by
            by_contra hc
            simp [hc] at ht1
          refine ⟨hl, ?_⟩
          simp [hl] at ht1
          rw [ht1]
          exact ht2
        have ha := pass_ans st (specSrc src) (specToks toks) pos.val
        simp only [hk', ↓reduceIte] at ha
        subst r1_post
        exact ha
  · cases cf with
    | Continue x => simp [unbranch] at hcf
    | Break e =>
      cases e with
      | Ok x => exact nomatch x
      | Err e =>
        simp [unbranch] at hcf
        subst hcf
        step*
        refine ⟨hg, Grow.refl s, ?_⟩
        refine ⟨hm, ?_⟩
        subst r1_post
        have hb' : b.val = 0 := hb0
        simp only [resErr, Agrees, hb', Nat.zero_div]
        exact parseRule_zero st _ _ _ _

end seedbed_python.parser
