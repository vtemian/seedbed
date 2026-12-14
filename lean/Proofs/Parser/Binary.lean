import Proofs.Parser.Sum
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def BinKind (k : token.TokenKind) : Prop :=
  k = .Plus ∨ k = .Minus ∨ k = .Star ∨ k = .Slash ∨ k = .DoubleSlash ∨ k = .Percent ∨ k = .At ∨
    k = .Vbar ∨ k = .Circumflex ∨ k = .Amper ∨ k = .LeftShift ∨ k = .RightShift

theorem kind_iff_bin (k k' : token.TokenKind) (hk' : BinKind k') :
    k.read_discriminant = k'.read_discriminant ↔ k = k' := by
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases k <;>
    simp [token.TokenKind.read_discriminant]

theorem BinKind.ne_eof {k : token.TokenKind} (hk : BinKind k) : k ≠ .EndOfFile := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem at_bin_spec (s : Parser) (pos : Usize) (k : token.TokenKind) (hk : BinKind k) :
    parser.«at» s pos k ⦃ b => b = true ↔
      ∃ h : pos.val < s.tokens.val.length, (s.tokens.val[pos.val]).kind = k ⦄ := by
  unfold parser.«at»
  dsimp only
  split
  · rename_i hlt
    step*
    subst_vars
    simp only [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, WP.spec_ok, decide_eq_true_eq,
      kind_iff_bin _ _ hk]
    exact ⟨fun h => ⟨by scalar_tac, h⟩, fun ⟨_, h⟩ => h⟩
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_exists]
    intro h
    scalar_tac

def parseLR (m : Memoized) (src : Slice U8) (s : Parser) (pos x : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let r ← descend s pos x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => left_recursive src s pos val m
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s)

theorem parseLR_seeded (m : Memoized) (src : Slice U8) (s : Parser) (pos x : Usize) (hx : 0 < x.val)
    (hl : pos.val < s.memo.val.length) (hu : memoAt s.memo.val[pos.val] m ≠ .Unknown) :
    parseLR m src s pos x ⦃ r s' => r = memoRes (memoAt s.memo.val[pos.val] m) ∧ s' = s ⦄ := by
  unfold parseLR
  step with descend_full as ⟨r0, hr0⟩
  step as ⟨cf, hcf⟩
  rcases hr0 with ⟨y, rfl, hy⟩ | ⟨hb0, o, rfl⟩
  · cases cf with
    | Break e => cases e with
      | Ok y => exact nomatch y
      | Err e => simp [unbranch] at hcf
    | Continue y =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      simp only []
      unfold left_recursive
      step with memo_get_exact as ⟨mm, hm1, hm2⟩
      have hmm := hm1 hl
      subst hmm
      split
      · rename_i h
        exact absurd h hu
      · step*
      · step*
  · exact absurd hb0 (by scalar_tac)

theorem parseLR_zero (m : Memoized) (src : Slice U8) (s : Parser) (pos x : Usize) (hx : x.val = 0) :
    parseLR m src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄ := by
  unfold parseLR
  step with descend_full as ⟨r0, hr0⟩
  step as ⟨cf, hcf⟩
  rcases hr0 with ⟨y, rfl, hy⟩ | ⟨hb0, o, rfl⟩
  · scalar_tac
  · cases cf with
    | Continue y => simp [unbranch] at hcf
    | Break e =>
      cases e with
      | Ok y => exact nomatch y
      | Err e =>
        simp [unbranch] at hcf
        subst hcf
        step*
        simp_all [resErr]

theorem binary_zero_gen (src : Slice U8) (s : Parser) (pos x : Usize) (which : expression.Binary)
    (m : Memoized)
    (hbl : ∀ src s pos x, expression.binary_left src s pos x which = parseLR m src s pos x)
    (hx : x.val = 0) :
    expression.binary src s pos x which ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄ := by
  unfold expression.binary
  rw [hbl]
  step with parseLR_zero m src s pos x hx as ⟨r, s1, h1, o, h2⟩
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

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
  (R : Spec.Rule) (p : Nat) (b : Spec.Res Spec.Value)

def binAlt (N : Spec.Rule) (op : token.TokenKind) : Spec.Peg Spec.Rule :=
  .seq [.ref R, .tok op, .ref N]

def passAlt (N : Spec.Rule) : Spec.Peg Spec.Rule := .seq [.ref N]

def bx (n : Nat) (e : Spec.Peg Spec.Rule) : Option (Spec.Res Spec.Value) :=
  Spec.exec src toks (Spec.run (Spec.grammar st) src toks n [(R, p, b)]) [(R, p, b)] e p

theorem bx_mono (e : Spec.Peg Spec.Rule) : Mono (fun n => bx st src toks R p b n e) :=
  fun n m h => Spec.exec_le src toks (fun q r' => Spec.run_le src toks (Spec.grammar st) n m h _ q r') _ e p

theorem keep_nil (g : Spec.Grammar Spec.Rule Spec.Value) (N R : Spec.Rule) (p : Nat) (b : Spec.Res Spec.Value)
    (h : g.leader N ≠ some R) : g.keep N [(R, p, b)] = [] := by
  unfold Spec.Grammar.keep
  cases hl : g.leader N with
  | none => rfl
  | some l =>
    by_cases hRl : R = l
    · subst hRl
      exact absurd hl h
    · simp [List.filter, hRl]

theorem N_drop (N : Spec.Rule) (hN : (Spec.grammar st).leader N ≠ some R) (n q : Nat) :
    Spec.run (Spec.grammar st) src toks n [(R, p, b)] q N =
      Spec.run (Spec.grammar st) src toks n [] q N :=
  Spec.run_drop src toks _ (keep_nil _ N R p b hN) q

theorem binAlt_fail (N : Spec.Rule) (op : token.TokenKind) (n : Nat) :
    bx st src toks R p .fail n (binAlt R N op) = some .fail := by
  simp [bx, binAlt, Spec.exec, Spec.execSeq, Spec.seedFor]

theorem binAlt_no (N : Spec.Rule) (op : token.TokenKind) (n q : Nat) (t : Spec.PTree Spec.Value)
    (hk : Spec.kindAt toks q ≠ some op) : bx st src toks R p (.ok t q) n (binAlt R N op) = some .fail := by
  simp [bx, binAlt, Spec.exec, Spec.execSeq, Spec.seedFor, hk, Spec.Peg.isCut]

theorem binAlt_yes (N : Spec.Rule) (hN : (Spec.grammar st).leader N ≠ some R) (hRN : R ≠ N)
    (op : token.TokenKind) (n q : Nat) (t : Spec.PTree Spec.Value)
    (hk : Spec.kindAt toks q = some op) : bx st src toks R p (.ok t q) n (binAlt R N op) =
      (Spec.run (Spec.grammar st) src toks n [] (q + 1) N).bind
        (tailRes (fun tr => .seq [t, .tok q, tr])) := by
  simp only [bx, binAlt, Spec.exec, Spec.execSeq, Spec.seedFor, Spec.Peg.isCut]
  simp only [and_self, ↓reduceIte, Option.bind_some, Bool.or_false, List.nil_append,
    List.cons_append, reduceCtorEq, false_and, N_drop st src toks R p _ N hN, hRN]
  rw [ite_eq_left_iff.mpr (fun h => absurd hk h)]
  congr 1

theorem passAlt_exec (N : Spec.Rule) (hN : (Spec.grammar st).leader N ≠ some R) (hRN : R ≠ N) (n : Nat) :
    bx st src toks R p b n (passAlt N) =
      (Spec.run (Spec.grammar st) src toks n [] p N).bind (tailRes (fun tr => .seq [tr])) := by
  simp only [bx, passAlt, Spec.exec, Spec.execSeq, Spec.seedFor]
  simp only [reduceCtorEq, false_and, ↓reduceIte, List.nil_append, N_drop st src toks R p _ N hN, hRN]
  congr 1

end

theorem action_bin (st : Spec.Stubs) (toks : List Spec.Tok) (R : Spec.Rule) (ops : List tree.Operator)
    (hR : R.isStub = false)
    (hs : ∀ src toks p q t, Spec.spineAction src toks R p q t = Spec.binaryRule (Spec.extra toks p q) ops t)
    (p q k i : Nat) (bop : tree.Operator) (l r : Spec.Node) (hi : ops[i]? = some bop) :
    (Spec.grammar st).action src toks R p q (.alt i (.seq [.val (.node l), .tok k, .val (.node r)])) =
      .node (.binOp l bop r (Spec.extra toks p q)) := by
  simp [grammar_action, hR, hs, Spec.binaryRule, hi, Spec.binary]

theorem action_pass (st : Spec.Stubs) (toks : List Spec.Tok) (R : Spec.Rule) (ops : List tree.Operator)
    (hR : R.isStub = false)
    (hs : ∀ src toks p q t, Spec.spineAction src toks R p q t = Spec.binaryRule (Spec.extra toks p q) ops t)
    (p q i : Nat) (v : Spec.Node) (hi : ops[i]? = none) :
    (Spec.grammar st).action src toks R p q (.alt i (.seq [.val (.node v)])) = .node v := by
  simp [grammar_action, hR, hs, Spec.binaryRule, hi, Spec.passOn]

def BinQ (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (R : Spec.Rule)
    (p : Nat) (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId) : Prop :=
  ∃ v, (Spec.grammar st).action src toks R p hit.«end».val t = .node v ∧ Means nodes hit.value v

theorem binary_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (b : Spec.Res Spec.Value) (s : Parser) (pos x : Usize)
    (M : Memoized) (N : Spec.Rule) (fN : RuleFn) (which : expression.Binary)
    (op : token.TokenKind) (bop : tree.Operator) (ops : List tree.Operator) (i : Nat)
    (hbl : ∀ src s pos x, expression.binary_left src s pos x which = parseLR M src s pos x)
    (hbr : ∀ src s pos x, expression.binary_right src s pos x which = fN src s pos x)
    (hbt : expression.binary_token which ⦃ k => k = op ⦄)
    (hbo : expression.binary_operator which ⦃ k => k = bop ⦄)
    (hop : BinKind op) (hbi : ops[i]? = some bop) (hR : (specRule M).isStub = false)
    (hs : ∀ src toks p q t, Spec.spineAction src toks (specRule M) p q t =
      Spec.binaryRule (Spec.extra toks p q) ops t)
    (hN : (Spec.grammar st).leader N ≠ some (specRule M)) (hRN : specRule M ≠ N) (hrk : rank N < rank (specRule M))
    (hx : 0 < x.val) (he : EndsEof toks) (hr : Room toks) (hfit : SeedsFit (specRule M) seeds pos.val)
    (hg : Good toks s) (hp : pos.val < toks.val.length) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) (addSeed seeds M pos.val b) (viewOf s)
      s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hT : RuleSpec st toks src N fN x) :
    expression.binary src s pos x which ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧
      Solid toks r ∧ IfOk r (MemoCorrect st (specSrc src) (specToks toks) (addSeed seeds M pos.val b)
        (viewOf s') s'.memo.val ∧ MemoSolid toks s'.memo.val) ∧
      Agree (fun n => bx st (specSrc src) (specToks toks) (specRule M) pos.val b n (binAlt (specRule M) N op))
        (x.val / 2)
        (fun t hit => BinQ st (specSrc src) (specToks toks) (specRule M) pos.val (viewOf s') (.alt i t) hit)
        (viewOf s').Big r ⦄ := by
  have ht := hg.1
  have hl : pos.val < s.memo.val.length := by rw [hml]; exact hp
  have hseed := hm.2 pos.val hl M
  simp only [addSeed, and_self, ↓reduceIte] at hseed
  have hfits := hg.2 pos.val hl M
  have hsolid := hms pos.val hl M
  have hne : op ≠ .EndOfFile := hop.ne_eof
  unfold expression.binary
  rw [hbl]
  rcases seedOk_cases hseed with ⟨hE, rfl⟩ | ⟨lv, node, q, hE, rfl, hmv⟩
  · step with parseLR_seeded M src s pos x hx hl (by rw [hE]; simp) as ⟨r1, s1, h1, h2⟩
    rw [hE] at h1
    simp only [memoRes] at h1
    subst h1
    subst s1
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e => simp [unbranch] at hcf
    | Continue val =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      step*
      subst_vars
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
        eventually_const (fun n => binAlt_fail st _ _ _ _ _ op n)⟩
  · rw [hE] at hfits
    have hsol := hsolid node q hE
    obtain ⟨hn0, hpq, hqle⟩ := hfits
    step with parseLR_seeded M src s pos x hx hl (by rw [hE]; simp) as ⟨r1, s1, h1, h2⟩
    rw [hE] at h1
    simp only [memoRes] at h1
    subst h1
    subst s1
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e => simp [unbranch] at hcf
    | Continue val =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      simp only []
      step with hbt as ⟨tk, htk⟩
      subst tk
      step with at_bin_spec s q op hop as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hk⟩ := hbb.mp hb
        have hk' := kindAt_of_at toks s q.val op ht hlt hk
        have hF : (fun n => bx st (specSrc src) (specToks toks) (specRule M) pos.val
            (.ok (.val (.node lv)) q.val) n (binAlt (specRule M) N op)) =
            fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (q.val + 1)
              N).bind (tailRes (fun tr => .seq [.val (.node lv), .tok q.val, tr])) :=
          funext (fun n => binAlt_yes st _ _ _ _ N hN hRN op n q.val _ hk')
        have hnext := next_lt_at he ht hlt hk hne
        step as ⟨i1, hi1⟩
        rw [hbr]
        step with hT (addSeed seeds M pos.val (.ok (.val (.node lv)) q.val)) s i1 he
          (SeedsFit.later (SeedsFit.add (rule := N) _ hfit hrk) (by scalar_tac)) hg
          (by scalar_tac) hml hm hms as ⟨r2, s2, hpost⟩
        obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hpost
        rw [hi1] at g6
        have hA := agree_tail (k := fun tr => .seq [.val (.node lv), .tok q.val, tr])
          (Q' := fun _ _ => True) (agree_of_agrees g6 (Q := fun _ _ => True) (fun _ _ _ => trivial))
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
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
            exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, hA⟩
          | some right =>
            simp only []
            step with hbo as ⟨o, ho⟩
            subst o
            have hlt2 : pos.val < right.«end».val := by have := g3.1; scalar_tac
            step with finish_range toks s2 _ pos right.«end» g1 hr hlt2 g3.2.1 as
              ⟨r3, s3, f1, f2, f3, f4⟩
            rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
            · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
            · obtain ⟨rv, hsa, hmr⟩ := g6
              obtain ⟨hs0, hs1, hs2⟩ := g4
              refine ⟨f1, g2.trans f2, ⟨by scalar_tac, g3.2.1, by rw [viewOf_nodes hn]; simp [hid]⟩,
                ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
                .seq [.val (.node lv), .tok q.val, .val (.node rv)], ?_, ?_⟩
              · rw [hF]
                exact eventually_bind (ev_run hsa) (eventually_const (fun _ => rfl))
              · refine ⟨.binOp lv bop rv (Spec.extra (specToks toks) pos.val right.«end».val),
                  action_bin st _ _ ops hR hs pos.val _ _ i bop _ _ hbi, ?_⟩
                rw [extra_range toks pos.val right.«end».val hpl hel hs0 hs2, hn]
                exact binop_means (viewOf s2) _ _ _ _ _ _ _ hid (hmv.grow g2.2) hmr
      · rename_i hb
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => binAlt_no st _ _ _ _ N
          op n q.val _ (kindAt_of_not_at toks s q.val _ ht (fun h => hb (hbb.mpr h))))⟩

theorem pass_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (b : Spec.Res Spec.Value) (s : Parser) (pos x : Usize)
    (M : Memoized) (N : Spec.Rule) (fN : RuleFn) (ops : List tree.Operator) (i : Nat)
    (hi : ops[i]? = none) (hR : (specRule M).isStub = false)
    (hs : ∀ src toks p q t, Spec.spineAction src toks (specRule M) p q t =
      Spec.binaryRule (Spec.extra toks p q) ops t)
    (hN : (Spec.grammar st).leader N ≠ some (specRule M)) (hRN : specRule M ≠ N) (hrk : rank N < rank (specRule M))
    (he : EndsEof toks) (hfit : SeedsFit (specRule M) seeds pos.val)
    (hg : Good toks s) (hp : pos.val < toks.val.length) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) (addSeed seeds M pos.val b) (viewOf s)
      s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hT : RuleSpec st toks src N fN x) :
    fN src s pos x ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧
      Solid toks r ∧ IfOk r (MemoCorrect st (specSrc src) (specToks toks) (addSeed seeds M pos.val b)
        (viewOf s') s'.memo.val ∧ MemoSolid toks s'.memo.val) ∧
      Agree (fun n => bx st (specSrc src) (specToks toks) (specRule M) pos.val b n (passAlt N))
        (x.val / 2) (fun t hit => BinQ st (specSrc src) (specToks toks) (specRule M) pos.val (viewOf s') (.alt i t) hit)
        (viewOf s').Big r ⦄ := by
  step with hT (addSeed seeds M pos.val b) s pos he
    (SeedsFit.add (rule := N) _ hfit hrk) hg hp hml hm hms as ⟨r3, s3, hpost⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hpost
  have hF3 : (fun n => bx st (specSrc src) (specToks toks) (specRule M) pos.val b n (passAlt N)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val N).bind
        (tailRes (fun tr => .seq [tr])) :=
    funext (fun n => passAlt_exec st _ _ _ _ b N hN hRN n)
  have hA3 := agree_tail (k := fun tr => .seq [tr])
    (Q' := fun t hit => BinQ st (specSrc src) (specToks toks) (specRule M) pos.val (viewOf s3) (.alt i t) hit)
    (agree_of_agrees c6 (Q := fun t hit => ∃ v, t = .val (.node v) ∧ Means (viewOf s3) hit.value v)
      (fun v _ h => ⟨v, rfl, h⟩))
    (fun t hit ⟨v, htv, hmv⟩ => ⟨v, by rw [htv]; exact action_pass st _ _ ops hR hs _ _ i v hi, hmv⟩)
  rw [← hF3] at hA3
  exact ⟨c1, c2, c3, c4, IfOk.and c5 c7, hA3⟩

def chainTo {V : Type} : List (Option (Spec.Res V)) → Nat → Option (Spec.Res V) → Option (Spec.Res V)
  | [], i, last => last.bind (chooseNext i (some .fail))
  | a :: l, i, last => a.bind (chooseNext i (chainTo l (i + 1) last))

theorem chainTo_none {V : Type} (alts : List (Option (Spec.Res V))) (i : Nat) (last : Option (Spec.Res V))
    (h : ∀ a ∈ alts, a = some .fail ∨ a = none) (hl : last = none) : chainTo alts i last = none := by
  induction alts generalizing i with
  | nil => simp [chainTo, hl]
  | cons a l ih =>
    rcases h a (List.mem_cons_self) with rfl | rfl
    · simp only [chainTo, Option.bind_some, chooseNext]
      exact ih (i + 1) (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    · simp [chainTo]

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
  (R N : Spec.Rule) (p : Nat) (b : Spec.Res Spec.Value)

theorem binAlt_zero (hN : (Spec.grammar st).leader N ≠ some R) (hRN : R ≠ N)
    (hb : b = .fail ∨ ∃ t q, b = .ok t q) (op : token.TokenKind) :
    bx st src toks R p b 0 (binAlt R N op) = some .fail ∨ bx st src toks R p b 0 (binAlt R N op) = none := by
  rcases hb with rfl | ⟨t, q, rfl⟩
  · exact Or.inl (binAlt_fail st src toks R p N op 0)
  · by_cases hk : Spec.kindAt toks q = some op
    · refine Or.inr ?_
      rw [binAlt_yes st src toks R p N hN hRN op 0 q t hk]
      rfl
    · exact Or.inl (binAlt_no st src toks R p N op 0 q t hk)

theorem passAlt_zero (hN : (Spec.grammar st).leader N ≠ some R) (hRN : R ≠ N) :
    bx st src toks R p b 0 (passAlt N) = none := by
  rw [passAlt_exec st src toks R p b N hN hRN 0]
  rfl

end

theorem lr_step (M : Memoized) (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize)
    (hlr : (specRule M).leftRecursive = true) (hgl : (Spec.grammar st).leftRec (specRule M) = true)
    (hD : ∀ seeds pos x, EndsEof toks → SeedsFit (specRule M) seeds pos.val →
      pos.val < toks.val.length → x.val + 1 = b.val → DispatchSpec st toks src seeds M pos x) :
    RuleSpec st toks src (specRule M) (parseLR M) b := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold parseLR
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
      have hfuel : (x.val + 1) / 2 = b.val / 2 := by rw [hx]
      rw [← hfuel]
      exact left_recursive_step st toks src seeds M s pos x hlr hgl hfit hg hp hml hm hms
        (hD seeds pos x he hfit hp hx)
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

structure BinAlt where
  which : expression.Binary
  op : token.TokenKind
  bop : tree.Operator

def rawChain (fN : RuleFn) : List BinAlt → Slice U8 → Parser → Usize → Usize →
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser)
  | [], src, s, pos, x => fN src s pos x
  | a :: l, src, s, pos, x => do
    let (r, s1) ← expression.binary src s pos x a.which
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      match val with
      | none => rawChain fN l src s1 pos x
      | some _ => ok (core.result.Result.Ok val, s1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, s1)

def AltOk (M : Memoized) (fN : RuleFn) (a : BinAlt) : Prop :=
  (∀ src s pos x, expression.binary_left src s pos x a.which = parseLR M src s pos x) ∧
  (∀ src s pos x, expression.binary_right src s pos x a.which = fN src s pos x) ∧
  expression.binary_token a.which ⦃ k => k = a.op ⦄ ∧
  expression.binary_operator a.which ⦃ k => k = a.bop ⦄ ∧
  BinKind a.op

theorem b_cases {st : Spec.Stubs} {src : Slice U8} {toks : alloc.vec.Vec token.Token}
    {seeds : Seeds} {M : Memoized} {pos : Usize} {b : Spec.Res Spec.Value} {s : Parser}
    (hl : pos.val < s.memo.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) (addSeed seeds M pos.val b) (viewOf s)
      s.memo.val) : b = .fail ∨ ∃ t q, b = .ok t q := by
  have hseed := hm.2 pos.val hl M
  simp only [addSeed, and_self, ↓reduceIte] at hseed
  rcases seedOk_cases hseed with ⟨-, rfl⟩ | ⟨v, node, q, -, rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, _, rfl⟩

theorem rawChain_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Spec.Res Spec.Value) (pos x : Usize)
    (M : Memoized) (N : Spec.Rule) (fN : RuleFn) (ops : List tree.Operator)
    (hR : (specRule M).isStub = false)
    (hs : ∀ src toks p q t, Spec.spineAction src toks (specRule M) p q t =
      Spec.binaryRule (Spec.extra toks p q) ops t)
    (hN : (Spec.grammar st).leader N ≠ some (specRule M)) (hRN : specRule M ≠ N) (hrk : rank N < rank (specRule M))
    (he : EndsEof toks) (hr : Room toks) (seeds : Seeds) (hfit : SeedsFit (specRule M) seeds pos.val)
    (hp : pos.val < toks.val.length) (hT : RuleSpec st toks src N fN x) :
    ∀ (l : List BinAlt) (i0 : Nat), (∀ a ∈ l, AltOk M fN a) →
      (∀ j, ops[i0 + j]? = (l.map (·.bop))[j]?) → ∀ (s : Parser), Good toks s →
      s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) (addSeed seeds M pos.val b) (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      rawChain fN l src s pos x ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧
        Solid toks r ∧ IfOk r (MemoCorrect st (specSrc src) (specToks toks) (addSeed seeds M pos.val b)
          (viewOf s') s'.memo.val ∧ MemoSolid toks s'.memo.val) ∧
        Agree (fun n => chainTo (l.map fun a => bx st (specSrc src) (specToks toks) (specRule M) pos.val b n
          (binAlt (specRule M) N a.op)) i0
          (bx st (specSrc src) (specToks toks) (specRule M) pos.val b n (passAlt N))) (x.val / 2)
          (fun t hit => BinQ st (specSrc src) (specToks toks) (specRule M) pos.val (viewOf s') t hit)
          (viewOf s').Big r ⦄ := by
  intro l
  induction l with
  | nil =>
    intro i0 _ hbis s hg hml hm hms
    have hi : ops[i0]? = none := by simpa using hbis 0
    unfold rawChain
    step with pass_step st toks src seeds b s pos x M N fN ops i0 hi hR hs hN hRN hrk he hfit hg hp hml hm
      hms hT as ⟨r1, s1, a1, a2, a3, a4, a5, a6⟩
    exact ⟨a1, a2, a3, a4, a5, agree_last a6⟩
  | cons a l ih =>
    intro i0 hl hbis s hg hml hm hms
    obtain ⟨hbl, hbr, hbt, hbo, hop⟩ := hl a (List.mem_cons_self)
    have hi : ops[i0]? = some a.bop := by simpa using hbis 0
    have hbis' : ∀ j, ops[(i0 + 1) + j]? = (l.map (·.bop))[j]? := fun j => by
      have := hbis (j + 1)
      rw [← Nat.add_assoc] at this
      simp only [List.map_cons, List.getElem?_cons_succ] at this
      rw [Nat.add_right_comm] at this
      exact this
    have hb := b_cases (st := st) (src := src) (toks := toks) (by rw [hml]; exact hp) hm
    unfold rawChain
    by_cases hx : x.val = 0
    · step with binary_zero_gen src s pos x a.which M hbl hx as ⟨r1, s1, h1, o, h2⟩
      subst s1
      subst h2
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
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          refine ⟨hg, Grow.refl _, trivial, trivial, trivial, ?_⟩
          have hxz : x.val / 2 = 0 := by rw [hx]
          show chainTo (List.map (fun a => bx st (specSrc src) (specToks toks) (specRule M) pos.val b
            (x.val / 2) (binAlt (specRule M) N a.op)) (a :: l)) i0
            (bx st (specSrc src) (specToks toks) (specRule M) pos.val b (x.val / 2) (passAlt N)) = none
          rw [hxz]
          refine chainTo_none _ _ _ ?_ (passAlt_zero st _ _ _ N _ b hN hRN)
          intro a' ha'
          obtain ⟨a'', -, rfl⟩ := List.mem_map.mp ha'
          exact binAlt_zero st _ _ _ N _ b hN hRN hb a''.op
    · have hx' : 0 < x.val := by scalar_tac
      step with binary_step st toks src seeds b s pos x M N fN a.which a.op a.bop ops i0 hbl hbr hbt hbo hop hi
        hR hs hN hRN hrk hx' he hr hfit hg hp hml hm hms hT as ⟨r1, s1, a1, a2, a3, a4, a5, a6⟩
      step as ⟨cf, hcf⟩
      cases cf with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [unbranch] at hcf
          subst hcf
          step*
          obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
          exact ⟨a1, a2, trivial, trivial, trivial, agree_first a6 (by simp [resErr])⟩
      | Continue val =>
        simp only [unbranch] at hcf
        subst hcf
        cases val with
        | some hit =>
          simp only [WP.spec_ok]
          exact ⟨a1, a2, a3, a4, a5, agree_first a6 (by simp)⟩
        | none =>
          simp only []
          step with ih (i0 + 1) (fun a' ha' => hl a' (List.mem_cons_of_mem _ ha')) hbis' s1 a1
            (by rw [a2.1]; exact hml) a5.1 a5.2 as ⟨r2, s2, b1, b2, b3, b4, b5, b6⟩
          exact ⟨b1, a2.trans b2, b3, b4, b5, agree_next (bx_mono st _ _ _ _ _ _) a6 b6⟩

theorem execChoice_chain {R V : Type} [DecidableEq R] (src : List Nat) (toks : List Spec.Tok)
    (call : Nat → R → Option (Spec.Res V)) (seeds : Spec.Seeds R V) (last : Spec.Peg R) (p : Nat) :
    ∀ (alts : List (Spec.Peg R)) (i : Nat), Spec.execChoice src toks call seeds (alts ++ [last]) i p =
      chainTo (alts.map fun a => Spec.exec src toks call seeds a p) i (Spec.exec src toks call seeds last p) := by
  intro alts
  induction alts with
  | nil =>
    intro i
    simp only [List.nil_append, execChoice_cons, chainTo, List.map_nil]
    rfl
  | cons a l ih =>
    intro i
    simp only [List.cons_append, execChoice_cons, chainTo, List.map_cons, ih]

theorem round_chain (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (R N : Spec.Rule)
    (p : Nat) (b : Spec.Res Spec.Value) (alts : List BinAlt)
    (hbody : (Spec.grammar st).body R = .choice (alts.map (fun a => binAlt R N a.op) ++ [passAlt N])) (n : Nat) :
    roundOf st src toks R p n b = (chainTo (alts.map fun a => bx st src toks R p b n (binAlt R N a.op)) 0
      (bx st src toks R p b n (passAlt N))).map (Spec.ruleRes (Spec.grammar st) src toks R p) := by
  simp only [roundOf, hbody, Spec.exec, execChoice_chain, List.map_map]
  rfl

theorem bin_dispatch (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (pos x : Usize)
    (M : Memoized) (N : Spec.Rule) (fN : RuleFn) (ops : List tree.Operator) (alts : List BinAlt)
    (hraw : ∀ src s pos x, memo_dispatch src s pos x M = rawChain fN alts src s pos x)
    (hbody : (Spec.grammar st).body (specRule M) =
      .choice (alts.map (fun a => binAlt (specRule M) N a.op) ++ [passAlt N]))
    (hR : (specRule M).isStub = false)
    (hs : ∀ src toks p q t, Spec.spineAction src toks (specRule M) p q t =
      Spec.binaryRule (Spec.extra toks p q) ops t)
    (hN : (Spec.grammar st).leader N ≠ some (specRule M)) (hRN : specRule M ≠ N) (hrk : rank N < rank (specRule M))
    (hl : ∀ a ∈ alts, AltOk M fN a) (hbis : ∀ j, ops[0 + j]? = (alts.map (·.bop))[j]?)
    (he : EndsEof toks) (hr : Room toks) (hfit : SeedsFit (specRule M) seeds pos.val)
    (hp : pos.val < toks.val.length) (hT : RuleSpec st toks src N fN x) :
    DispatchSpec st toks src seeds M pos x := by
  intro s b hg hml hm hms
  rw [hraw]
  refine WP.spec_mono (rawChain_step st toks src b pos x M N fN ops hR hs hN hRN hrk he hr seeds hfit hp hT
    alts 0 hl hbis s hg hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  exact ⟨a1, a2, a3, a4, a5, round_of_agree (fun n => round_chain st _ _ _ N _ b alts hbody n) a6⟩

theorem bin_rule_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (M : Memoized) (N : Spec.Rule) (fN : RuleFn) (ops : List tree.Operator)
    (alts : List BinAlt)
    (hraw : ∀ src s pos x, memo_dispatch src s pos x M = rawChain fN alts src s pos x)
    (hbody : (Spec.grammar st).body (specRule M) =
      .choice (alts.map (fun a => binAlt (specRule M) N a.op) ++ [passAlt N]))
    (hR : (specRule M).isStub = false)
    (hs : ∀ src toks p q t, Spec.spineAction src toks (specRule M) p q t =
      Spec.binaryRule (Spec.extra toks p q) ops t)
    (hN : (Spec.grammar st).leader N ≠ some (specRule M)) (hRN : specRule M ≠ N) (hrk : rank N < rank (specRule M))
    (hl : ∀ a ∈ alts, AltOk M fN a) (hbis : ∀ j, ops[0 + j]? = (alts.map (·.bop))[j]?)
    (hlr : (specRule M).leftRecursive = true) (hgl : (Spec.grammar st).leftRec (specRule M) = true)
    (hr : Room toks) (hT : ∀ c, c.val + 1 = b.val → RuleSpec st toks src N fN c) :
    RuleSpec st toks src (specRule M) (parseLR M) b :=
  lr_step M st toks src b hlr hgl (fun seeds pos x he hfit hp hx =>
    bin_dispatch st toks src seeds pos x M N fN ops alts hraw hbody hR hs hN hRN hrk hl hbis he hr hfit hp
      (hT x hx))

end seedbed_python.parser
