import Proofs.Parser.BinaryRound
import Proofs.Parser.Memoised
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser.FastBinary

abbrev StateOut := Result (Out × Parser)
abbrev Peek := Parser → Usize → Result (Option tree.Operator)
abbrev Loop := Parser → Hit tree.NodeId → StateOut

def rustTry (r : Out) (s : Parser) (k : Option (Hit tree.NodeId) → StateOut) : StateOut := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue arg => k arg
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s)

theorem rustTry_eq (r : Out) (s : Parser) (k : Option (Hit tree.NodeId) → StateOut) :
    rustTry r s k = match r with
      | .Err err => ok (.Err err, s)
      | .Ok arg => k arg := by
  cases r <;> simp [rustTry, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

def body (src : Slice U8) (pos x : Usize) (peek : Peek) (rhs : RuleFn) (loop : Loop)
    (s : Parser) (left : Hit tree.NodeId) : StateOut := do
  let op ← peek s left.«end»
  match op with
  | none => ok (.Ok (some left), s)
  | some op =>
    let i ← left.«end» + 1#usize
    let (r, s1) ← rhs src s i x
    rustTry r s1 fun
      | none => ok (.Ok (some left), s1)
      | some right => do
        let (r1, s2) ← action.finish s1 (.Expr (.BinOp left.value op right.value)) pos right.«end»
        rustTry r1 s2 fun
          | none => ok (.Ok none, s2)
          | some next => loop s2 next

def PickSpec (ops : List BinAlt) (peek : Peek) : Prop :=
  ∀ s e, peek s e ⦃ r => Pick (Spec.kindAt (specToks s.tokens) e.val) ops r ⦄

abbrev Tokens := alloc.vec.Vec token.Token

theorem right_lt {toks : Tokens} {s : Parser} {ops : List BinAlt}
    {e : Nat} {op : tree.Operator} (he : EndsEof toks) (ht : s.tokens = toks)
    (hpick : Pick (Spec.kindAt (specToks toks) e) ops (some op)) : e + 1 < toks.val.length := by
  obtain ⟨_, a, _, _, _, hk, _, hkind⟩ := hpick
  have hh : ∃ h : e < s.tokens.val.length, (s.tokens.val[e]).kind = a.op := by
    by_contra hn
    exact kindAt_of_not_at _ _ _ _ ht hn hk
  obtain ⟨hlt, hk'⟩ := hh
  exact next_lt_at he ht hlt hk' hkind.ne_eof

def Post (toks : Tokens) (src : Slice U8) (seeds : Seeds) (R : Spec.Rule) (pos x : Usize)
    (s : Parser) (b : Ans) (e : Nat) (r : Out) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧ Solid toks r ∧
  IfOk r (MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
    MemoSolid toks s'.memo.val) ∧
  AgreesFrom (roundOf (specSrc src) (specToks toks) R pos.val) toks.val.length
    (x.val / 2) (viewOf s') b e r

theorem loop_step (toks : Tokens) (src : Slice U8) (seeds : Seeds) (pos x : Usize)
    (R N : Spec.Rule) (ops : List BinAlt) (h : Level R N ops) (peek : Peek) (rhs : RuleFn)
    (loop : Loop) (hloop : ∀ s left, loop s left = body src pos x peek rhs loop s left)
    (hop : PickSpec ops peek) (hN : RuleSpec toks src N rhs x)
    (he : EndsEof toks) (hr : Room toks) (hfit : SeedsFit R seeds pos.val) :
    ∀ k (s : Parser) (left : Hit tree.NodeId) (l : Spec.Node),
    toks.val.length - left.«end».val < k → Good toks s →
    s.memo.val.length = toks.val.length →
    MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val → HitOk toks pos s (.Ok (some left)) →
    Solid toks (.Ok (some left)) → Means (viewOf s) left.value l →
    FirstHit (roundOf (specSrc src) (specToks toks) R pos.val) (val l left.«end».val) left.«end».val →
    loop s left ⦃ r s' => Post toks src seeds R pos x s (val l left.«end».val) left.«end».val r s' ⦄ := by
  intro k
  induction k with
  | zero => intro s left l hk; exact absurd hk (Nat.not_lt_zero _)
  | succ k ih =>
    intro s left l hk hg hml hm hms hhit hs hmv hfirst
    rw [hloop]
    unfold body
    step with hop s left.«end» as ⟨op, hpick⟩
    rw [hg.1] at hpick
    cases op with
    | none =>
      simp only [WP.spec_ok]
      exact ⟨hg, Grow.refl _, hhit, hs, ⟨hm, hms⟩, l, stop h l hfirst (.inl hpick), hmv⟩
    | some op =>
      have hnext := right_lt he hg.1 hpick
      have hleft := hhit.1
      have hsize := hr.2.1
      simp only []
      step as ⟨i, hi⟩
      step with hN seeds s i he (hfit.later (by scalar_tac)) hg (by scalar_tac) hml hm hms as
        ⟨r, s1, hpost⟩
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hpost
      rw [hi] at g6
      rw [rustTry_eq]
      cases r with
      | Err err =>
        simp only [WP.spec_ok]
        exact ⟨g1, g2, trivial, trivial, trivial, rhs_break h l hpick g6⟩
      | Ok found =>
        cases found with
        | none =>
          simp only [WP.spec_ok]
          exact ⟨g1, g2, hhit.mono g2, hs, ⟨g5, g7⟩, l, stop h l hfirst (.inr g6), hmv.grow g2.2⟩
        | some right =>
          simp only []
          have hri := g3.1
          have hq := g3.2.1
          have hlt : pos.val < right.«end».val := by scalar_tac
          step with finish_range toks s1 _ pos right.«end» g1 hr hlt hq as
            ⟨r1, s2, f1, f2, f3, f4⟩
          rw [rustTry_eq]
          rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
          · simp only [WP.spec_ok]
            exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
          obtain ⟨rv, hsa, hmr⟩ := g6
          have hoplt : left.«end».val < right.«end».val := by scalar_tac
          have hevent := rhs_ok (src := specSrc src) (p := pos.val) h l hpick hsa
          have hnew : Means (viewOf s2) id
              (.binOp l op rv (Spec.extra (specToks toks) pos.val right.«end».val)) := by
            rw [extra_range toks pos.val right.«end».val hpl hel g4.1 g4.2.2, hn]
            exact binop_means (viewOf s1) _ _ _ _ _ _ _ hid (hmv.grow g2.2) hmr
          have hhit' : HitOk toks pos s2 (.Ok (some ⟨id, right.«end»⟩)) :=
            ⟨Nat.le_of_lt hlt, hq, by rw [viewOf_nodes hn]; simp [hid]⟩
          have hk' : toks.val.length - right.«end».val < k := by scalar_tac
          have hml' : s2.memo.val.length = toks.val.length := by rw [f2.1, g2.1, hml]
          have hm' : MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val := by
            rw [f3]
            exact MemoCorrect.grow g5 f2.2
          have hs' : MemoSolid toks s2.memo.val := by rw [f3]; exact g7
          simp only []
          step with ih s2 ⟨id, right.«end»⟩ _ hk' f1 hml' hm' hs' hhit'
            ⟨g4.1, g4.2.1, g4.2.2⟩ hnew (hfirst.next hevent hoplt) as
            ⟨r2, s3, zpost⟩
          obtain ⟨z1, z2, z3, z4, z5, z6⟩ := zpost
          exact ⟨z1, g2.trans (f2.trans z2), z3, z4, z5,
            AgreesFrom.prev (roundOf_mono _ _ _ _) hevent hoplt hq z6⟩

abbrev Loops := Slice U8 → Usize → Usize → Loop

def raw (rhs : RuleFn) (loops : Loops) : RuleFn := fun src s pos x => do
  let (r, s1) ← rhs src s pos x
  rustTry r s1 fun
    | none => ok (.Ok none, s1)
    | some left =>
      if left.«end» <= pos then ok (.Ok none, s1)
      else loops src pos x s1 left

theorem done {toks : Tokens} {src : Slice U8} {seeds : Seeds} {R : Spec.Rule}
    {pos x : Usize} {s s' : Parser} {r : Out}
    (hl : Spec.pythonGrammar.leftRec R = true)
    (h : Post toks src seeds R pos x s .fail pos.val r s') :
    RulePost toks src seeds R pos ((x.val + 1) / 2) s r s' := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
  refine ⟨g1, g2, g3, g4, ifOk_fst g5, AgreesFrom.initial hl ?_, ifOk_snd g5⟩
  rw [specToks_length]
  exact g6

theorem raw_step (toks : Tokens) (src : Slice U8) (x : Usize)
    (R N : Spec.Rule) (ops : List BinAlt) (h : Level R N ops) (peek : Peek) (rhs : RuleFn)
    (loops : Loops)
    (hloop : ∀ pos s left, loops src pos x s left =
      body src pos x peek rhs (loops src pos x) s left)
    (hop : PickSpec ops peek) (hr : Room toks) (hN : RuleSpec toks src N rhs x) :
    RawSpec toks src R (raw rhs loops) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold raw
  step with hN seeds s pos he (hfit.lower h.lower) hg hp hml hm hms as ⟨r, s1, hpost⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hpost
  have ha := head_agree h g6
  rw [rustTry_eq]
  cases r with
  | Err err =>
    simp only [WP.spec_ok]
    apply done h.left
    refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
    cases err with
    | InvalidSyntax _ => exact loopAns_error _ ha
    | TooDeep _ => exact loopNone_here _ ha
    | TooLarge => exact ha
  | Ok found =>
    cases found with
    | none =>
      simp only [WP.spec_ok]
      exact done h.left ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, loopAns_stop _ ha trivial⟩
    | some left =>
      obtain ⟨l, hv, hl⟩ := ha
      simp only []
      split
      · rename_i hle
        simp only [WP.spec_ok]
        apply done h.left
        refine ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, loopAns_stop _ hv ?_⟩
        simp only [Stops]
        scalar_tac
      · rename_i hgt
        have hlt : pos.val < left.«end».val := by scalar_tac
        have hq := g3.2.1
        have hfirst : FirstHit (roundOf (specSrc src) (specToks toks) R pos.val)
            (val l left.«end».val) left.«end».val :=
          .inr ⟨_, _, Nat.le_refl _, hv⟩
        have hk := Nat.lt_succ_self (toks.val.length - left.«end».val)
        step with loop_step toks src seeds pos x R N ops h peek rhs (loops src pos x)
          (hloop pos) hop hN he hr hfit _ s1 left l hk g1
          (by rw [g2.1, hml]) g5 g7 g3 g4 hl hfirst as ⟨r1, s2, hpost'⟩
        obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hpost'
        exact done h.left ⟨z1, g2.trans z2, z3, z4, z5,
          AgreesFrom.prev (roundOf_mono _ _ _ _) hv hlt hq z6⟩

def probe (s : Parser) (e : Usize) : List BinAlt → Result (Option tree.Operator)
  | [] => ok none
  | a :: rest => do
    let b ← parser.«at» s e a.op
    if b then ok (some a.bop) else probe s e rest

theorem probe_spec (s : Parser) (e : Usize) (ops : List BinAlt)
    (h : ∀ a ∈ ops, BinKind a.op) :
    probe s e ops ⦃ r => Pick (Spec.kindAt (specToks s.tokens) e.val) ops r ⦄ := by
  induction ops with
  | nil => simp [probe, Pick]
  | cons a rest ih =>
    rw [probe]
    have ha := h a List.mem_cons_self
    step with at_bin_spec s e a.op ha as ⟨b, hb⟩
    split
    · rename_i hyes
      obtain ⟨hlt, hk⟩ := hb.mp hyes
      simp only [WP.spec_ok]
      exact ⟨[], a, rest, rfl, by simp, kindAt_of_at _ _ _ _ rfl hlt hk, rfl, ha⟩
    · rename_i hno
      have hn := kindAt_of_not_at _ s e.val a.op rfl (fun h => hno (hb.mpr h))
      step with ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) as ⟨r, hr⟩
      cases r with
      | none =>
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hn
        · exact hr _ hc
      | some op =>
        obtain ⟨front, c, back, rfl, hf, hk, ho, hc⟩ := hr
        refine ⟨a :: front, c, back, rfl, ?_, hk, ho, hc⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hn
        · exact hf d hd

def Safe (toks : Tokens) (src : Slice U8) (rhs : RuleFn) (x : Usize) : Prop :=
  ∀ s i, Good toks s → i.val ≤ toks.val.length →
    rhs src s i x ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks i s' r ⦄

theorem loop_total (toks : Tokens) (src : Slice U8) (pos x : Usize)
    (ops : List BinAlt) (peek : Peek) (rhs : RuleFn) (loop : Loop)
    (hloop : ∀ s left, loop s left = body src pos x peek rhs loop s left)
    (hop : PickSpec ops peek) (hr : Room toks) (hN : Safe toks src rhs x) :
    ∀ k (s : Parser) (left : Hit tree.NodeId), toks.val.length - left.«end».val < k →
    Good toks s → HitOk toks pos s (.Ok (some left)) →
    loop s left ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  intro k
  induction k with
  | zero => intro s left hk; exact absurd hk (Nat.not_lt_zero _)
  | succ k ih =>
    intro s left hk hg hhit
    rw [hloop]
    unfold body
    step with hop s left.«end» as ⟨op, hpick⟩
    cases op with
    | none =>
      simp only [WP.spec_ok]
      exact ⟨hg, Grow.refl _, hhit⟩
    | some op =>
      obtain ⟨_, a, _, _, _, hkind, _, _⟩ := hpick
      have hh : ∃ h : left.«end».val < s.tokens.val.length,
          (s.tokens.val[left.«end».val]).kind = a.op := by
        by_contra hn
        exact kindAt_of_not_at _ _ _ _ rfl hn hkind
      obtain ⟨hlt, _⟩ := hh
      rw [hg.1] at hlt
      have hleft := hhit.1
      have hsize := hr.2.1
      simp only []
      step as ⟨i, hi⟩
      step with hN s i hg (by scalar_tac) as ⟨r, s1, g1, g2, g3⟩
      rw [rustTry_eq]
      cases r with
      | Err err =>
        simp only [WP.spec_ok]
        exact ⟨g1, g2, trivial⟩
      | Ok found =>
        cases found with
        | none =>
          simp only [WP.spec_ok]
          exact ⟨g1, g2, hhit.mono g2⟩
        | some right =>
          simp only []
          have hri := g3.1
          have hq := g3.2.1
          have hlt : pos.val < right.«end».val := by scalar_tac
          step with finish_range toks s1 _ pos right.«end» g1 hr hlt hq as
            ⟨r1, s2, f1, f2, f3, f4⟩
          rw [rustTry_eq]
          rcases f4 with ⟨rfl, _⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
          · simp only [WP.spec_ok]
            exact ⟨f1, g2.trans f2, trivial⟩
          have hhit' : HitOk toks pos s2 (.Ok (some ⟨id, right.«end»⟩)) :=
            ⟨Nat.le_of_lt hlt, hq, by rw [viewOf_nodes hn]; simp [hid]⟩
          have hk' : toks.val.length - right.«end».val < k := by scalar_tac
          simp only []
          step with ih s2 ⟨id, right.«end»⟩ hk' f1 hhit' as ⟨r2, s3, z1, z2, z3⟩
          exact ⟨z1, g2.trans (f2.trans z2), z3⟩

theorem raw_total (toks : Tokens) (src : Slice U8) (x : Usize)
    (ops : List BinAlt) (peek : Peek) (rhs : RuleFn) (loops : Loops)
    (hloop : ∀ pos s left, loops src pos x s left =
      body src pos x peek rhs (loops src pos x) s left)
    (hop : PickSpec ops peek) (hr : Room toks) (hN : Safe toks src rhs x) :
    Safe toks src (raw rhs loops) x := by
  intro s pos hg hp
  unfold raw
  step with hN s pos hg hp as ⟨r, s1, g1, g2, g3⟩
  rw [rustTry_eq]
  cases r with
  | Err err =>
    simp only [WP.spec_ok]
    exact ⟨g1, g2, trivial⟩
  | Ok found =>
    cases found with
    | none =>
      simp only [WP.spec_ok]
      exact ⟨g1, g2, trivial⟩
    | some left =>
      simp only []
      split
      · simp only [WP.spec_ok]
        exact ⟨g1, g2, trivial⟩
      · have hk := Nat.lt_succ_self (toks.val.length - left.«end».val)
        step with loop_total toks src pos x ops peek rhs (loops src pos x) (hloop pos)
          hop hr hN _ s1 left hk g1 g3 as ⟨r1, s2, z1, z2, z3⟩
        exact ⟨z1, g2.trans z2, z3⟩

end seedbed_python.parser.FastBinary
