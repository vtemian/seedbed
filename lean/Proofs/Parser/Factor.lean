import Proofs.Parser.Memo
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def UnaryAlt : token.TokenKind → tree.UnaryOperator → Prop
  | .Plus, .UAdd => True
  | .Minus, .USub => True
  | .Tilde, .Invert => True
  | _, _ => False

def isUnaryKind (k : token.TokenKind) : Bool :=
  k = .Plus || k = .Minus || k = .Tilde

section
variable {X : Type} [DecidableEq X] (st : Spec.Stubs X) (src : List Nat) (toks : List Spec.Tok)

omit [DecidableEq X] in
theorem grammar_body (r : Spec.Rule X) : (Spec.grammar st).body r = Spec.spine st.body r := rfl

omit [DecidableEq X] in
theorem grammar_leftRec (r : Spec.Rule X) :
    (Spec.grammar st).leftRec r = if r.isStub then st.leftRec r else r.leftRecursive := rfl

omit [DecidableEq X] in
theorem grammar_action (r : Spec.Rule X) (tk : List Spec.Tok) (p q : Nat) (t : Spec.PTree Spec.Value) :
    (Spec.grammar st).action tk r p q t =
      if r.isStub then st.action tk r p q t else Spec.spineAction tk r p q t := rfl

macro "spec_unfold" : tactic => `(tactic| simp [Spec.parseRule, Spec.run,
  grammar_body, grammar_leftRec, grammar_action, Spec.spine, Spec.Rule.isStub,
  Spec.Rule.leftRecursive, Spec.Rule.written, Spec.Body.factor, Spec.Body.rule,
  Spec.exec, Spec.execChoice, Spec.execSeq, Spec.ruleRes, Spec.spineAction, Spec.unaryRule,
  Spec.unary, Spec.passOn, Spec.Res.outcome, Spec.seedFor, Spec.Peg.isCut])

macro "spec_close" : tactic => `(tactic| (spec_unfold <;> simp [*] <;> try spec_unfold))

theorem spec_factor_hit (n p : Nat) (k : token.TokenKind) (op : tree.UnaryOperator)
    (hop : UnaryAlt k op) (hk : Spec.kindAt toks p = some k) (v : Spec.Node) (q : Nat)
    (hres : Spec.run (Spec.grammar st) src toks n (p + 1) .factor = some (.ok (.val (.node v)) q)) :
    Spec.parseRule (Spec.grammar st) src toks (n + 1) .factor p =
      some (.matched (.node (.unaryOp op v (Spec.extra toks p q))) q) := by
  cases k <;> cases op <;> simp only [UnaryAlt] at hop <;> spec_unfold <;> simp [hk, hres] <;>
    spec_unfold

theorem spec_factor_err (n p : Nat) (k : token.TokenKind) (op : tree.UnaryOperator)
    (hop : UnaryAlt k op) (hk : Spec.kindAt toks p = some k)
    (hres : Spec.run (Spec.grammar st) src toks n (p + 1) .factor = some .error) :
    Spec.parseRule (Spec.grammar st) src toks (n + 1) .factor p = some .error := by
  cases k <;> cases op <;> simp only [UnaryAlt] at hop <;> spec_unfold <;> simp [hk, hres] <;>
    spec_unfold

theorem spec_factor_none (n p : Nat) (k : token.TokenKind) (op : tree.UnaryOperator)
    (hop : UnaryAlt k op) (hk : Spec.kindAt toks p = some k)
    (hres : Spec.run (Spec.grammar st) src toks n (p + 1) .factor = none) :
    Spec.parseRule (Spec.grammar st) src toks (n + 1) .factor p = none := by
  cases k <;> cases op <;> simp only [UnaryAlt] at hop <;> spec_unfold <;> simp [hk, hres]

theorem spec_factor_fail (n p : Nat) (k : token.TokenKind) (op : tree.UnaryOperator)
    (hop : UnaryAlt k op) (hk : Spec.kindAt toks p = some k)
    (hres : Spec.run (Spec.grammar st) src toks n (p + 1) .factor = some .fail) :
    Spec.parseRule (Spec.grammar st) src toks (n + 1) .factor p =
      Spec.parseRule (Spec.grammar st) src toks n .power p := by
  cases k <;> cases op <;> simp only [UnaryAlt] at hop
  all_goals
    cases hpw : Spec.run (Spec.grammar st) src toks n p .power with
    | none => spec_close
    | some r =>
      have hs := run_shaped _ _ _ _ _ _ _ hpw
      match r, hs with
      | .ok (.val v) q, _ => spec_close
      | .fail, _ => spec_close
      | .error, _ => spec_close

theorem spec_factor_plain (n p : Nat)
    (hk : ∀ k op, UnaryAlt k op → Spec.kindAt toks p ≠ some k) :
    Spec.parseRule (Spec.grammar st) src toks (n + 1) .factor p =
      Spec.parseRule (Spec.grammar st) src toks n .power p := by
  have h1 := hk .Plus .UAdd trivial
  have h2 := hk .Minus .USub trivial
  have h3 := hk .Tilde .Invert trivial
  clear hk
  cases hpw : Spec.run (Spec.grammar st) src toks n p .power with
  | none => spec_close
  | some r =>
    have hs := run_shaped _ _ _ _ _ _ _ hpw
    match r, hs with
    | .ok (.val v) q, _ => spec_close
    | .fail, _ => spec_close
    | .error, _ => spec_close

theorem succ_of_le {n₀ n : Nat} (h : n₀ + 1 ≤ n) : ∃ m, n = m + 1 ∧ n₀ ≤ m :=
  ⟨n - 1, by scalar_tac, by scalar_tac⟩

theorem ans_factor_hit (p : Nat) (k : token.TokenKind) (op : tree.UnaryOperator)
    (hop : UnaryAlt k op) (hk : Spec.kindAt toks p = some k) (v : Spec.Node) (q : Nat)
    (h : SpecAns st src toks .factor (p + 1) (.matched (.node v) q)) :
    SpecAns st src toks .factor p (.matched (.node (.unaryOp op v (Spec.extra toks p q))) q) := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀ + 1, fun n hn' => ?_⟩
  obtain ⟨m, rfl, hm⟩ := succ_of_le hn'
  exact spec_factor_hit st src toks m p k op hop hk v q (run_of_parseRule (hn m hm))

theorem ans_factor_err (p : Nat) (k : token.TokenKind) (op : tree.UnaryOperator)
    (hop : UnaryAlt k op) (hk : Spec.kindAt toks p = some k)
    (h : SpecAns st src toks .factor (p + 1) .error) :
    SpecAns st src toks .factor p .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀ + 1, fun n hn' => ?_⟩
  obtain ⟨m, rfl, hm⟩ := succ_of_le hn'
  exact spec_factor_err st src toks m p k op hop hk (run_of_parseRule (hn m hm))

theorem parseRule_none_le {n m : Nat} {r : Spec.Rule X} {p : Nat} (hnm : n ≤ m)
    (h : Spec.parseRule (Spec.grammar st) src toks m r p = none) :
    Spec.parseRule (Spec.grammar st) src toks n r p = none := by
  cases hn : Spec.parseRule (Spec.grammar st) src toks n r p with
  | none => rfl
  | some o =>
    rw [Spec.parseRule_mono src toks _ hnm hn] at h
    cases h

theorem factor_reduce (p : Nat)
    (hF : ∀ k op, UnaryAlt k op → Spec.kindAt toks p ≠ some k ∨
      (Spec.kindAt toks p = some k ∧ SpecAns st src toks .factor (p + 1) .noMatch)) :
    (∀ n, Spec.parseRule (Spec.grammar st) src toks n .power p = none →
      Spec.parseRule (Spec.grammar st) src toks (n + 1) .factor p = none) ∧
    (∃ n₀, ∀ n, n₀ ≤ n → Spec.parseRule (Spec.grammar st) src toks (n + 1) .factor p =
      Spec.parseRule (Spec.grammar st) src toks n .power p) := by
  by_cases hk : ∃ k op, UnaryAlt k op ∧ Spec.kindAt toks p = some k
  · obtain ⟨k, op, hop, hkk⟩ := hk
    rcases hF k op hop with hne | ⟨_, n₀, hn₀⟩
    · exact absurd hkk hne
    · have hfail : ∀ n, n₀ ≤ n → Spec.run (Spec.grammar st) src toks n (p + 1) .factor = some .fail :=
        fun n hn => run_of_parseRule (hn₀ n hn)
      refine ⟨fun n hpw => ?_, n₀, fun n hn => spec_factor_fail st src toks n p k op hop hkk (hfail n hn)⟩
      cases hr : Spec.run (Spec.grammar st) src toks n (p + 1) .factor with
      | none => exact spec_factor_none st src toks n p k op hop hkk hr
      | some r =>
        have h1 := Spec.run_mono src toks _ (Nat.le_max_left n n₀) hr
        have h2 := hfail (max n n₀) (Nat.le_max_right n n₀)
        rw [h1] at h2
        cases h2
        rw [spec_factor_fail st src toks n p k op hop hkk hr]
        exact hpw
  · have hk' : ∀ k op, UnaryAlt k op → Spec.kindAt toks p ≠ some k :=
      fun k op hop h => hk ⟨k, op, hop, h⟩
    exact ⟨fun n hpw => by rw [spec_factor_plain st src toks n p hk']; exact hpw, 0,
      fun n _ => spec_factor_plain st src toks n p hk'⟩

theorem ans_shift {r r' : Spec.Rule X} {p : Nat} {o : Spec.Outcome Spec.Value}
    (h : ∃ n₀, ∀ n, n₀ ≤ n → Spec.parseRule (Spec.grammar st) src toks (n + 1) r p =
      Spec.parseRule (Spec.grammar st) src toks n r' p)
    (ha : SpecAns st src toks r' p o) : SpecAns st src toks r p o := by
  obtain ⟨n₀, hn⟩ := h
  obtain ⟨m₀, hm⟩ := ha
  refine ⟨max n₀ m₀ + 1, fun n hn' => ?_⟩
  obtain ⟨m, rfl, hle⟩ := succ_of_le hn'
  rw [hn m (Nat.le_trans (Nat.le_max_left _ _) hle)]
  exact hm m (Nat.le_trans (Nat.le_max_right _ _) hle)

end

theorem descend_full (s : Parser) (pos : Usize) (budget : Usize) :
    descend s pos budget ⦃ r => (∃ v, r = .Ok v ∧ v.val + 1 = budget.val) ∨
      (budget.val = 0 ∧ ∃ o, r = .Err (.TooDeep o)) ⦄ := by
  unfold descend
  split
  · step*
  · step*

theorem kind_iff (k k' : token.TokenKind) (hk' : k' = .Plus ∨ k' = .Minus ∨ k' = .Tilde) :
    k.read_discriminant = k'.read_discriminant ↔ k = k' := by
  rcases hk' with rfl | rfl | rfl <;> cases k <;> simp [token.TokenKind.read_discriminant]

theorem at_unary_spec (s : Parser) (pos : Usize) (k : token.TokenKind)
    (hk : k = .Plus ∨ k = .Minus ∨ k = .Tilde) :
    parser.«at» s pos k ⦃ b => b = true ↔
      ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = k ⦄ := by
  unfold parser.«at»
  dsimp only
  split
  · rename_i hlt
    step*
    subst_vars
    simp only [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, WP.spec_ok, decide_eq_true_eq,
      kind_iff _ _ hk]
    exact ⟨fun h => ⟨by scalar_tac, h⟩, fun ⟨_, h⟩ => h⟩
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists]
    intro h
    scalar_tac

theorem end_offset_range (s : Parser) (pos e : Usize) (hlt : pos.val < e.val)
    (he : e.val ≤ s.tokens.val.length) :
    end_offset s pos e ⦃ v => ∃ h : e.val - 1 < s.tokens.val.length,
      v = (s.tokens.val[e.val - 1]).range.«end» ⦄ := by
  unfold end_offset
  split
  · dsimp only
    split
    · step*
    · scalar_tac
  · scalar_tac

theorem finish_range (toks : alloc.vec.Vec token.Token) (s : Parser) (kind : tree.NodeKind)
    (pos e : Usize) (hg : Good toks s) (hr : Room toks) (hlt : pos.val < e.val)
    (he : e.val ≤ toks.val.length) :
    action.finish s kind pos e ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      ((r = .Err .TooLarge ∧ U32.max < s'.nodes.val.length) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val = s.nodes.val.length ∧ ∃ h1 : pos.val < toks.val.length,
        ∃ h2 : e.val - 1 < toks.val.length,
        s'.nodes.val = s.nodes.val ++ [⟨kind, ⟨(toks.val[pos.val]).range.start,
          (toks.val[e.val - 1]).range.«end»⟩⟩]) ⦄ := by
  have ht := hg.1
  have hpl : pos.val < s.tokens.val.length := by rw [ht]; scalar_tac
  unfold action.finish action.add_node
  step with start_offset_exact s pos hpl as ⟨a, ha⟩
  step with end_offset_range s pos e hlt (by rw [ht]; exact he) as ⟨c, hc1, hc⟩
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
    step*
    all_goals first
      | (cases residual with
         | Ok x => exact nomatch x
         | Err _ => simp_all [unbranch])
      | (refine ⟨Good.more hg rfl rfl (by rw [hv]; simp),
          ⟨rfl, by rw [hv]; exact List.prefix_append _ _⟩,
          Or.inr ⟨index, by simp_all [unbranch], by scalar_tac, by rw [← ht]; exact hpl,
            by rw [← ht]; exact hc1, ?_⟩⟩
         rw [hv, ha, hc]
         subst ht
         rfl)
  | Err e =>
    simp only []
    have hgt : U32.max < s.nodes.val.length := by
      by_contra hc'
      obtain ⟨x, hx, _⟩ := hr1 (by scalar_tac)
      cases hx
    step*
    all_goals first
      | (simp_all [unbranch]; done)
      | (cases residual with
         | Ok x => exact nomatch x
         | Err _ => simp_all [unbranch, resErr, Grow.refl])

def unaryKind : expression.Unary → token.TokenKind
  | .Not => .KwNot
  | .Plus => .Plus
  | .Minus => .Minus
  | .Invert => .Tilde

def unaryOpOf : expression.Unary → tree.UnaryOperator
  | .Not => .Not
  | .Plus => .UAdd
  | .Minus => .USub
  | .Invert => .Invert

def UPost {X : Type} [DecidableEq X] (st : Spec.Stubs X) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (which : expression.Unary) (pos b : Nat) (nodes : List tree.Node) :
    core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Prop
  | .Ok none => Spec.kindAt (specToks toks) pos ≠ some (unaryKind which) ∨
    (Spec.kindAt (specToks toks) pos = some (unaryKind which) ∧
      SpecAns st (specSrc src) (specToks toks) .factor (pos + 1) .noMatch)
  | .Ok (some hit) => Spec.kindAt (specToks toks) pos = some (unaryKind which) ∧
    ∃ v, SpecAns st (specSrc src) (specToks toks) .factor (pos + 1) (.matched (.node v) hit.«end».val) ∧
      Means nodes hit.value (.unaryOp (unaryOpOf which) v (Spec.extra (specToks toks) pos hit.«end».val))
  | .Err .InvalidSyntax => Spec.kindAt (specToks toks) pos = some (unaryKind which) ∧
    SpecAns st (specSrc src) (specToks toks) .factor (pos + 1) .error
  | .Err (.TooDeep _) => b = 0 ∨ (Spec.kindAt (specToks toks) pos = some (unaryKind which) ∧
    Spec.parseRule (Spec.grammar st) (specSrc src) (specToks toks) ((b - 1) / 2) .factor (pos + 1) = none)
  | .Err .TooLarge => U32.max < nodes.length

theorem unary_means (l : List tree.Node) (id operand : tree.NodeId) (op : tree.UnaryOperator)
    (range : text.TextRange) (v : Spec.Node) (hid : id.val = l.length) (hv : Means l operand v) :
    Means (l ++ [⟨.UnaryOp op operand, range⟩]) id (.unaryOp op v (specSpan range)) := by
  obtain ⟨k, hk⟩ := hv
  refine ⟨k + 1, ?_⟩
  simp only [meaning, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  rw [meaning_le (List.prefix_append _ _) k operand v hk]
  rfl

theorem extra_range (toks : alloc.vec.Vec token.Token) (p e : Nat) (hp : p < toks.val.length)
    (he : e - 1 < toks.val.length) (he0 : 0 < e)
    (hs : Spec.isLayoutKind (toks.val[e - 1]).kind = false) :
    Spec.extra (specToks toks) p e =
      specSpan ⟨(toks.val[p]).range.start, (toks.val[e - 1]).range.«end»⟩ := by
  have hq : (specToks toks)[e - 1]? = some (specTok toks.val[e - 1]) := by
    simp [specToks, he]
  have he' : e - 1 + 1 = e := by scalar_tac
  have hx := Spec.extra_of_solid (p := p) hq (by simp [specTok, hs])
  rw [he'] at hx
  rw [hx]
  simp [Spec.startOf, specToks, specTok, specSpan, hp]

theorem kindAt_of_at (toks : alloc.vec.Vec token.Token) (s : Parser) (p : Nat) (k : token.TokenKind)
    (ht : s.tokens = toks) (hlt : p < s.tokens.val.length) (hk : (s.tokens.val[p]).kind = k) :
    Spec.kindAt (specToks toks) p = some k := by
  subst ht
  rw [kindAt_specToks]
  simp [hlt, hk]

theorem kindAt_of_not_at (toks : alloc.vec.Vec token.Token) (s : Parser) (p : Nat) (k : token.TokenKind)
    (ht : s.tokens = toks)
    (hn : ¬ ∃ h : p < s.tokens.val.length, (s.tokens.val[p]).kind = k) :
    Spec.kindAt (specToks toks) p ≠ some k := by
  subst ht
  rw [kindAt_specToks]
  intro h
  apply hn
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨t, ht1, ht2⟩ := h
  have hl : p < s.tokens.val.length := by
    by_contra hc
    simp [hc] at ht1
  refine ⟨hl, ?_⟩
  simp [hl] at ht1
  rw [ht1]
  exact ht2

theorem unary_token_exact (which : expression.Unary) :
    expression.unary_token which ⦃ k => k = unaryKind which ⦄ := by
  cases which <;> simp [expression.unary_token, unaryKind]

theorem unary_operator_exact (which : expression.Unary) :
    expression.unary_operator which ⦃ k => k = unaryOpOf which ⦄ := by
  cases which <;> simp [expression.unary_operator, unaryOpOf]

theorem unary_step {X : Type} [DecidableEq X] (st : Spec.Stubs X) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (s : Parser) (pos b : Usize) (which : expression.Unary)
    (hw : which = .Plus ∨ which = .Minus ∨ which = .Invert) (hfit : SeedsFit (X := X) .factor seeds pos.val)
    (he : EndsEof toks) (hml : s.memo.val.length = toks.val.length) (hg : Good toks s) (hr : Room toks)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds s.nodes.val s.memo.val)
    (hms : MemoSolid toks s.memo.val)
    (hF : ∀ b', b'.val + 1 = b.val → RuleSpec st toks src .factor expression.parse_factor b') :
    expression.unary src s pos b which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧
      Solid toks r ∧ IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds s'.nodes.val s'.memo.val) ∧
      UPost st toks src which pos.val b.val s'.nodes.val r ∧ IfOk r (MemoSolid toks s'.memo.val) ⦄ := by
  have ht := hg.1
  unfold expression.unary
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
      step with unary_token_exact as ⟨tk, htk⟩
      subst htk
      step with at_unary_spec s pos (unaryKind which)
        (by rcases hw with rfl | rfl | rfl <;> simp [unaryKind]) as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hk⟩ := hbb.mp hb
        rcases hw with rfl | rfl | rfl
        all_goals
          have hk' := kindAt_of_at toks s pos.val _ ht hlt hk
          step as ⟨i, hi⟩
          step with hF _ hx seeds s i he (SeedsFit.later hfit (by scalar_tac)) hg
            (by rw [hi]; exact next_lt_at he ht hlt hk (by simp [unaryKind])) hml hm hms as
            ⟨r1, s1, h1⟩
          step as ⟨cf1, hcf1⟩
          obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
          cases cf1 with
          | Continue val1 =>
            simp only [unbranch] at hcf1
            subst hcf1
            cases val1 with
            | none =>
              simp only []
              step*
              subst r2_post
              refine ⟨g1, g2, trivial, trivial, g5, Or.inr ⟨hk', ?_⟩, g7⟩
              rw [← hi]
              exact g6
            | some operand =>
              simp only []
              step with unary_operator_exact as ⟨uo, huo⟩
              simp only [unaryOpOf] at huo
              subst huo
              have hlt2 : pos.val < operand.«end».val := by have := g3.1; scalar_tac
              step with finish_range toks s1 _ pos operand.«end» g1 hr hlt2 g3.2.1 as
                ⟨r2, s2, f1, f2, f3, f4⟩
              have hm2 : MemoCorrect st (specSrc src) (specToks toks) seeds s2.nodes.val s2.memo.val := by
                rw [f3]; exact MemoCorrect.grow g5 f2.2
              rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
              · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen, trivial⟩
              · obtain ⟨v, hsa, hmv⟩ := g6
                have hsol := g4
                obtain ⟨hs0, hs1, hs2⟩ := hsol
                refine ⟨f1, g2.trans f2, ⟨by scalar_tac, g3.2.1, by rw [hn]; simp [hid]⟩, g4, hm2,
                  ⟨hk', v, by rw [← hi]; exact hsa, ?_⟩, by rw [f3]; exact g7⟩
                rw [extra_range toks pos.val operand.«end».val hpl hel hs0 hs2, hn]
                exact unary_means _ _ _ _ _ _ hid hmv
          | Break residual =>
            cases residual with
            | Ok y => exact nomatch y
            | Err e =>
              simp only [unbranch] at hcf1
              subst hcf1
              simp only []
              step*
              subst r2_post
              refine ⟨g1, g2, trivial, trivial, g5, ?_, g7⟩
              cases e with
              | InvalidSyntax => exact ⟨hk', by rw [← hi]; exact g6⟩
              | TooDeep o =>
                have hb1 : b.val - 1 = x.val := by scalar_tac
                refine Or.inr ⟨hk', ?_⟩
                rw [hb1, ← hi]
                exact g6
              | TooLarge => exact g6
      · rename_i hb
        step*
        subst r1_post
        exact ⟨hg, Grow.refl s, trivial, trivial, hm, Or.inl (kindAt_of_not_at toks s pos.val _ ht
          (fun h => hb (hbb.mpr h))), hms⟩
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
        exact ⟨hg, Grow.refl s, trivial, trivial, trivial, Or.inl hb0, trivial⟩

theorem unary_alt (which : expression.Unary)
    (hw : which = .Plus ∨ which = .Minus ∨ which = .Invert) :
    UnaryAlt (unaryKind which) (unaryOpOf which) := by
  rcases hw with rfl | rfl | rfl <;> trivial

theorem unary_exit {X : Type} [DecidableEq X] (st : Spec.Stubs X) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (which : expression.Unary)
    (hw : which = .Plus ∨ which = .Minus ∨ which = .Invert) (p b : Nat) (nodes : List tree.Node)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError)
    (hu : UPost st toks src which p b nodes r) (hne : r ≠ .Ok none) :
    Agrees st (specSrc src) (specToks toks) .factor p ((b + 1) / 2) nodes r := by
  have hop := unary_alt which hw
  match r, hu with
  | .Ok none, _ => exact absurd rfl hne
  | .Ok (some hit), ⟨hk, v, hsa, hmv⟩ =>
    exact ⟨_, ans_factor_hit st _ _ p _ _ hop hk v _ hsa, hmv⟩
  | .Err .InvalidSyntax, ⟨hk, hsa⟩ => exact ans_factor_err st _ _ p _ _ hop hk hsa
  | .Err .TooLarge, h => exact h
  | .Err (.TooDeep _), h =>
    simp only [Agrees]
    by_cases hb : b = 0
    · subst hb
      exact parseRule_zero st _ _ _ _
    · rcases h with h | ⟨hk, hn⟩
      · exact absurd h hb
      · have he : (b + 1) / 2 = (b - 1) / 2 + 1 := by scalar_tac
        rw [he]
        exact spec_factor_none st _ _ _ p _ _ hop hk (run_none_of_parseRule hn)

theorem factor_from_power {X : Type} [DecidableEq X] (st : Spec.Stubs X) (src : List Nat)
    (toks : List Spec.Tok) (p b : Nat) (nodes : List tree.Node)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError)
    (hF : ∀ k op, UnaryAlt k op → Spec.kindAt toks p ≠ some k ∨
      (Spec.kindAt toks p = some k ∧ SpecAns st src toks .factor (p + 1) .noMatch))
    (h : Agrees st src toks .power p (b / 2) nodes r) :
    Agrees st src toks .factor p ((b + 1) / 2) nodes r := by
  obtain ⟨t1, t2⟩ := factor_reduce st src toks p hF
  match r, h with
  | .Ok none, h => exact ans_shift st src toks t2 h
  | .Ok (some hit), ⟨v, hsa, hmv⟩ => exact ⟨v, ans_shift st src toks t2 hsa, hmv⟩
  | .Err .InvalidSyntax, h => exact ans_shift st src toks t2 h
  | .Err .TooLarge, h => exact h
  | .Err (.TooDeep _), h =>
    exact parseRule_none_le st src toks (by scalar_tac) (t1 _ h)

theorem unary_none_alt {X : Type} [DecidableEq X] (st : Spec.Stubs X)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (p b1 b2 b3 : Nat) (n1 n2 n3 : List tree.Node)
    (h1 : UPost st toks src .Plus p b1 n1 (.Ok none)) (h2 : UPost st toks src .Minus p b2 n2 (.Ok none))
    (h3 : UPost st toks src .Invert p b3 n3 (.Ok none)) :
    ∀ k op, UnaryAlt k op → Spec.kindAt (specToks toks) p ≠ some k ∨
      (Spec.kindAt (specToks toks) p = some k ∧
        SpecAns st (specSrc src) (specToks toks) .factor (p + 1) .noMatch) := by
  intro k op hop
  cases k <;> cases op <;> simp only [UnaryAlt] at hop
  · exact h1
  · exact h2
  · exact h3

theorem factor_raw_step {X : Type} [DecidableEq X] (st : Spec.Stubs X)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds) (s : Parser) (pos b : Usize)
    (hg : Good toks s) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hml : s.memo.val.length = toks.val.length) (he : EndsEof toks) (hfit : SeedsFit (X := X) .factor seeds pos.val)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds s.nodes.val s.memo.val)
    (hms : MemoSolid toks s.memo.val)
    (hF : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .factor expression.parse_factor c)
    (hP : RuleSpec st toks src .power expression.parse_power b) :
    expression.factor_raw src s pos b ⦃ r s' =>
      RulePost st toks src seeds .factor pos ((b.val + 1) / 2) s r s' ⦄ := by
  unfold expression.factor_raw
  step with unary_step st toks src seeds s pos b .Plus (Or.inl rfl) hfit he hml hg hr hm hms hF as
    ⟨r1, s1, a1, a2, a3, a4, a5, a6, a7⟩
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
      exact ⟨a1, a2, trivial, trivial, a5, unary_exit st toks src .Plus (Or.inl rfl) _ _ _ _ a6
        (by simp [resErr]), a7⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | some hit =>
      simp only [WP.spec_ok]
      exact ⟨a1, a2, a3, a4, a5, unary_exit st toks src .Plus (Or.inl rfl) _ _ _ _ a6 (by simp), a7⟩
    | none =>
      simp only []
      step with unary_step st toks src seeds s1 pos b .Minus (Or.inr (Or.inl rfl)) hfit he (by rw [a2.1]; exact hml) a1 hr a5 a7 hF as
        ⟨r2, s2, c1, c2, c3, c4, c5, c6, c7⟩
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
          exact ⟨c1, a2.trans c2, trivial, trivial, c5, unary_exit st toks src .Minus
            (Or.inr (Or.inl rfl)) _ _ _ _ c6 (by simp [resErr]), c7⟩
      | Continue val2 =>
        simp only [unbranch] at hcf2
        subst hcf2
        cases val2 with
        | some hit =>
          simp only [WP.spec_ok]
          exact ⟨c1, a2.trans c2, c3, c4, c5, unary_exit st toks src .Minus (Or.inr (Or.inl rfl))
            _ _ _ _ c6 (by simp), c7⟩
        | none =>
          simp only []
          step with unary_step st toks src seeds s2 pos b .Invert (Or.inr (Or.inr rfl)) hfit he (by rw [c2.1, a2.1]; exact hml) c1 hr c5 c7 hF as
            ⟨r3, s3, d1, d2, d3, d4, d5, d6, d7⟩
          step as ⟨cf3, hcf3⟩
          cases cf3 with
          | Break residual =>
            cases residual with
            | Ok y => exact nomatch y
            | Err e =>
              simp only [unbranch] at hcf3
              subst hcf3
              step*
              subst_vars
              exact ⟨d1, a2.trans (c2.trans d2), trivial, trivial, d5, unary_exit st toks src .Invert
                (Or.inr (Or.inr rfl)) _ _ _ _ d6 (by simp [resErr]), d7⟩
          | Continue val3 =>
            simp only [unbranch] at hcf3
            subst hcf3
            cases val3 with
            | some hit =>
              simp only [WP.spec_ok]
              exact ⟨d1, a2.trans (c2.trans d2), d3, d4, d5, unary_exit st toks src .Invert
                (Or.inr (Or.inr rfl)) _ _ _ _ d6 (by simp), d7⟩
            | none =>
              simp only []
              step with hP seeds s3 pos he (SeedsFit.lower hfit (by simp [rank])) d1 hp
                (by rw [d2.1, c2.1, a2.1]; exact hml) d5 d7 as ⟨r4, s4, e1⟩
              obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e1
              exact ⟨e1, a2.trans (c2.trans (d2.trans e2)), e3, e4, e5,
                factor_from_power st _ _ pos.val b.val _ _
                  (unary_none_alt st toks src pos.val _ _ _ _ _ _ a6 c6 d6) e6, e7⟩

theorem parse_factor_step {X : Type} [DecidableEq X] (st : Spec.Stubs X)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks)
    (hF : ∀ c, c.val + 2 = b.val → RuleSpec st toks src .factor expression.parse_factor c)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .power expression.parse_power c) :
    RuleSpec st toks src .factor expression.parse_factor b := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold expression.parse_factor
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
      have hseed : seeds .Factor pos.val = none := SeedsFit.none_at hfit (by simp [rank, specRule])
      have hfuel : (x.val + 1) / 2 = b.val / 2 := by rw [hx]
      unfold memoized
      step with memo_get_exact as ⟨m, hm1, hm2⟩
      split
      · unfold memo_dispatch
        step with factor_raw_step st toks src seeds s pos x hg hr hp hml he hfit hm hms
          (fun c hc => hF c (by scalar_tac)) (hP x hx) as ⟨r1, s1, h1⟩
        obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
        rw [hfuel] at g6
        step as ⟨cf1, hcf1⟩
        cases cf1 with
        | Continue val =>
          simp only [unbranch] at hcf1
          subst hcf1
          simp only []
          step with remember_exact as ⟨r2, s2, k1, k2, k3, k4, k5⟩
          obtain ⟨u1, u2, u3, u4⟩ := memo_update st toks src seeds s1 s2 pos .Factor val _ g1 g5 g7
            g3 g4 hseed g6 k2 k3 k4 k5
          subst k1
          refine ⟨u1, g2.trans u2, ?_, g4, u3, ?_, u4⟩
          · exact g3.mono u2
          · rw [k3]; exact g6
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err e =>
            simp only [unbranch] at hcf1
            subst hcf1
            step*
            subst_vars
            exact ⟨g1, g2, trivial, trivial, g5, by simpa [resErr] using g6, g7⟩
      · have hl : pos.val < s.memo.val.length := by
          by_contra hc
          have := hm2 (by scalar_tac)
          cases this
        have he := hm.2 pos.val hl .Factor
        rw [hseed, ← hm1 hl] at he
        step*
        subst_vars
        exact ⟨hg, Grow.refl s, trivial, trivial, hm, he, hms⟩
      · rename_i node e
        have hl : pos.val < s.memo.val.length := by
          by_contra hc
          have := hm2 (by scalar_tac)
          cases this
        have he := hm.2 pos.val hl .Factor
        rw [hseed, ← hm1 hl] at he
        have hfit := hg.2 pos.val hl .Factor
        rw [← hm1 hl] at hfit
        have hsol := hms pos.val hl .Factor node e (by rw [← hm1 hl])
        step*
        subst_vars
        exact ⟨hg, Grow.refl s, hitOk_memoRes hfit, hsol, hm, he, hms⟩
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
