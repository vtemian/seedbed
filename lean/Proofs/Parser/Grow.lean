import Proofs.Parser.FirstRound
import Proofs.Parser.StopGrowth
import Proofs.Parser.Assign
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable {V : Type} (rd : Nat → Spec.Res V → Option (Spec.Res V))

def Eventually {α : Type} (f : Nat → Option α) (a : α) : Prop :=
  ∃ n₀, ∀ n, n₀ ≤ n → f n = some a

def LoopAns (len : Nat) (best : Spec.Res V) (e : Nat) (final : Spec.Res V) : Prop :=
  ∃ n₀, ∀ n k, n₀ ≤ n → len - e < k → Spec.growLoop (rd n) k best e = some final

def LoopNone (f : Nat) (best : Spec.Res V) (e : Nat) : Prop :=
  ∀ k, Spec.growLoop (rd f) k best e = none

def Stops (e : Nat) : Spec.Res V → Prop
  | .ok _ q => ¬ e < q
  | .fail => True
  | .cutFail => True
  | .error => False

theorem loopAns_stop {len : Nat} {best r : Spec.Res V} {e : Nat}
    (h : Eventually (fun n => rd n best) r) (hs : Stops e r) : LoopAns rd len best e best := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n k hn' hk => ?_⟩
  obtain ⟨k', rfl, -⟩ := succ_of_le (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk))
  simp only [Spec.growLoop, hn n hn', Option.bind_some]
  match r, hs with
  | .ok t q, hs =>
    simp only [Stops] at hs
    simp [hs]
  | .fail, _ => rfl
  | .cutFail, _ => rfl

theorem loopAns_error {len : Nat} {best : Spec.Res V} {e : Nat}
    (h : Eventually (fun n => rd n best) .error) : LoopAns rd len best e .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n k hn' hk => ?_⟩
  obtain ⟨k', rfl, -⟩ := succ_of_le (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk))
  simp only [Spec.growLoop, hn n hn', Option.bind_some]

theorem loopAns_next {len : Nat} {best final : Spec.Res V} {e q : Nat} {t : Spec.PTree V}
    (h : Eventually (fun n => rd n best) (.ok t q)) (hq : e < q) (hql : q ≤ len)
    (hl : LoopAns rd len (.ok t q) q final) : LoopAns rd len best e final := by
  obtain ⟨n₀, hn⟩ := h
  obtain ⟨m₀, hm⟩ := hl
  refine ⟨max n₀ m₀, fun n k hn' hk => ?_⟩
  obtain ⟨k', rfl, -⟩ := succ_of_le (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk))
  simp only [Spec.growLoop, hn n (by scalar_tac), Option.bind_some, hq, ↓reduceIte]
  exact hm n k' (by scalar_tac) (by scalar_tac)

theorem loopNone_here {best : Spec.Res V} {e f : Nat} (h : rd f best = none) :
    LoopNone rd f best e := by
  intro k
  cases k with
  | zero => rfl
  | succ k => simp [Spec.growLoop, h]

theorem loopNone_next (hmono : ∀ n m b, n ≤ m → Spec.Le (rd n b) (rd m b))
    {best : Spec.Res V} {e q f : Nat} {t : Spec.PTree V}
    (h : Eventually (fun n => rd n best) (.ok t q)) (hq : e < q) (hl : LoopNone rd f (.ok t q) q) :
    LoopNone rd f best e := by
  intro k
  cases k with
  | zero => rfl
  | succ k =>
    obtain ⟨n₀, hn⟩ := h
    simp only [Spec.growLoop]
    cases hr : rd f best with
    | none => rfl
    | some r =>
      have h1 := hmono f (max f n₀) best (Nat.le_max_left _ _) r hr
      have h2 : rd (max f n₀) best = some (.ok t q) := hn _ (Nat.le_max_right _ _)
      rw [h2] at h1
      cases h1
      simp only [Option.bind_some, hq, ↓reduceIte]
      exact hl k

theorem loopNone_le (hmono : ∀ n m b, n ≤ m → Spec.Le (rd n b) (rd m b)) {best : Spec.Res V}
    {e f f' : Nat} (hf : f' ≤ f) (h : LoopNone rd f best e) : LoopNone rd f' best e := by
  intro k
  cases hg : Spec.growLoop (rd f') k best e with
  | none => rfl
  | some r =>
    have := Spec.growLoop_le (fun b => hmono f' f b hf) k k (Nat.le_refl k) best e r hg
    rw [h k] at this
    cases this

end

section
variable (src : List Nat) (toks : List Spec.Tok)

theorem roundOf_mono (r : Spec.Rule) (p : Nat) :
    ∀ n m b, n ≤ m → Spec.Le (roundOf src toks r p n b) (roundOf src toks r p m b) :=
  fun n m _ h => Spec.Le.map _ (Spec.exec_le src toks
    (fun q r' => Spec.run_le src toks Spec.pythonGrammar n m h _ q r') _ _ p)

theorem run_leftRec {r : Spec.Rule} (h : Spec.pythonGrammar.leftRec r = true) (n p : Nat) :
    Spec.run Spec.pythonGrammar src toks (n + 1) [] p r =
      Spec.growLoop (roundOf src toks r p n) (toks.length + 1) .fail p := by
  simp only [Spec.run_succ, h, ↓reduceIte, Spec.keep_nil]
  rfl

end

def RoundAgrees (rd : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value))
    (b : Spec.Res Spec.Value) (f : Nat) (nodes : View) :
    core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Prop
  | .Ok none => Eventually (fun n => rd n b) .fail
  | .Ok (some hit) => ∃ v, Eventually (fun n => rd n b) (.ok (.val (.node v)) hit.«end».val) ∧
    Means nodes hit.value v
  | .Err (.InvalidSyntax _) => Eventually (fun n => rd n b) .error
  | .Err (.TooDeep _) => rd f b = none
  | .Err .TooLarge => nodes.Big

def BestOk (toks : alloc.vec.Vec token.Token) (pos : Usize) (nodes : View) :
    Memo → Usize → Spec.Res Spec.Value → Prop
  | .NoMatch, e, .fail => e.val = pos.val
  | .Matched node q, e, .ok (.val (.node v)) q' => e = q ∧ q.val = q' ∧ Means nodes node v ∧
    pos.val < q.val ∧ q.val ≤ toks.val.length ∧ node.val < nodes.nodes.length ∧
    Solid toks (.Ok (some ⟨node, q⟩))
  | _, _, _ => False

def FinalOk (nodes : View) :
    core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Spec.Res Spec.Value → Prop
  | .Ok none, .fail => True
  | .Ok (some hit), .ok (.val (.node v)) q => hit.«end».val = q ∧ Means nodes hit.value v
  | _, _ => False

theorem BestOk.grow {toks : alloc.vec.Vec token.Token} {pos : Usize} {l l' : View}
    {best : Memo} {e : Usize} {b : Spec.Res Spec.Value} (h : BestOk toks pos l best e b)
    (hp : l.Sub l') : BestOk toks pos l' best e b := by
  match best, b, h with
  | .NoMatch, .fail, h => exact h
  | .Matched node q, .ok (.val (.node v)) q', ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
    exact ⟨h1, h2, h3.grow hp, h4, h5, Nat.lt_of_lt_of_le h6 hp.1.length_le, h7⟩

theorem BestOk.facts {toks : alloc.vec.Vec token.Token} {pos : Usize} {s : Parser}
    {best : Memo} {e : Usize} {b : Spec.Res Spec.Value} (h : BestOk toks pos (viewOf s) best e b) :
    MemoFits toks.val.length s.arena.nodes.val.length pos.val best ∧ SeedOk (viewOf s) b best ∧
      HitOk toks pos s (memoRes best) ∧ Solid toks (memoRes best) ∧
      FinalOk (viewOf s) (memoRes best) b ∧ pos.val ≤ e.val := by
  match best, b, h with
  | .NoMatch, .fail, h => exact ⟨trivial, trivial, trivial, trivial, trivial, by rw [h]⟩
  | .Matched node q, .ok (.val (.node v)) q', ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
    subst h1
    exact ⟨⟨h6, Nat.le_of_lt h4, h5⟩, ⟨h2, h3⟩, ⟨Nat.le_of_lt h4, h5, h6⟩, h7, ⟨h2, h3⟩,
      Nat.le_of_lt h4⟩

theorem MemoCorrect.reseed {src : List Nat}
    {toks : List Spec.Tok} {seeds seeds1 : Seeds} {nodes : View} {memo memo' : List LogicalRow}
    {m : Memoized} {pos : Nat} {best : Spec.Res Spec.Value} {e : Memo}
    (hm : MemoCorrect src toks seeds1 nodes memo)
    (hagree : ∀ r i, ¬ (r = m ∧ i = pos) → seeds1 r i = seeds r i)
    (hlr : (specRule m).leftRecursive = true)
    (hs : SeedOk nodes best e) (hl : memo'.length = memo.length)
    (he : ∀ i (h : i < memo'.length) r, memoAt memo'[i] r =
      if i = pos ∧ r = m then e else memoAt (memo[i]'(hl ▸ h)) r) :
    MemoCorrect src toks (addSeed seeds m pos best) nodes memo' := by
  refine ⟨⟨hm.1.1, fun r i b hb => ?_⟩, fun i hi r => ?_⟩
  · simp only [addSeed] at hb
    split at hb
    · rename_i hc
      obtain ⟨rfl, -⟩ := hc
      exact hlr
    · rename_i hc
      rw [← hagree r i hc] at hb
      exact hm.1.2 r i b hb
  · have h2 := hm.2 i (hl ▸ hi) r
    simp only [addSeed]
    rw [he i hi r]
    by_cases hc : r = m ∧ i = pos
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [and_self, ↓reduceIte]
      exact hs
    · have hc' : ¬ (i = pos ∧ r = m) := fun h => hc ⟨h.2, h.1⟩
      simp only [hc, hc', ↓reduceIte]
      rw [hagree r i hc] at h2
      exact h2

def LoopPost (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (m : Memoized) (pos : Usize)
    (rd : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)) (b : Spec.Res Spec.Value)
    (e f : Nat) (s' : Parser) : core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Prop
  | .Ok o => ∃ final, LoopAns rd toks.val.length b e final ∧ FinalOk (viewOf s') (.Ok o) final ∧
    MemoCorrect (specSrc src) (specToks toks) (addSeed seeds m pos.val final) (viewOf s')
      s'.memo.val ∧ MemoSolid toks s'.memo.val
  | .Err (.InvalidSyntax _) => LoopAns rd toks.val.length b e .error
  | .Err (.TooDeep _) => LoopNone rd f b e
  | .Err .TooLarge => (viewOf s').Big

def DispatchSpec (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (m : Memoized) (pos x : Usize) : Prop :=
  ∀ s b, Good toks s → s.memo.val.length = toks.val.length →
    MemoCorrect (specSrc src) (specToks toks) (addSeed seeds m pos.val b) (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    memo_dispatch src s pos x m ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧
      Solid toks r ∧ IfOk r (MemoCorrect (specSrc src) (specToks toks) (addSeed seeds m pos.val b)
        (viewOf s') s'.memo.val ∧ MemoSolid toks s'.memo.val) ∧
      RoundAgrees (roundOf (specSrc src) (specToks toks) (specRule m) pos.val) b (x.val / 2)
        (viewOf s') r ⦄

theorem put_best {toks : alloc.vec.Vec token.Token}
    {src : Slice U8} {seeds seeds1 : Seeds} {m : Memoized} {pos : Usize} {s s1 : Parser} {best : Memo}
    {b : Spec.Res Spec.Value}
    (hg : Good toks s) (hm : MemoCorrect (specSrc src) (specToks toks) seeds1 (viewOf s) s.memo.val)
    (hag : ∀ r i, ¬ (r = m ∧ i = pos.val) → seeds1 r i = seeds r i)
    (hlr : (specRule m).leftRecursive = true) (hms : MemoSolid toks s.memo.val)
    (bf : MemoFits toks.val.length s.arena.nodes.val.length pos.val best) (bs : SeedOk (viewOf s) b best)
    (bso : Solid toks (memoRes best))
    (e1 : s1.tokens = s.tokens) (e2 : s1.arena = s.arena) (ep : s1.patterns = s.patterns)
    (hv : StorageValid s1) (hl : s1.memo.val.length = s.memo.val.length)
    (e3 : ∀ i (h : i < s1.memo.val.length) r, memoAt s1.memo.val[i] r =
      if i = pos.val ∧ r = m then best else memoAt (s.memo.val[i]'(hl ▸ h)) r) :
    Good toks s1 ∧ Grow s s1 ∧
      MemoCorrect (specSrc src) (specToks toks) (addSeed seeds m pos.val b) (viewOf s1) s1.memo.val ∧
      MemoSolid toks s1.memo.val := by
  have ev : viewOf s1 = viewOf s := by simp only [viewOf, e2]
  refine ⟨⟨e1.trans hg.1, fun i hi r => ?_, hv⟩,
    ⟨hl, by rw [ev]; exact View.Sub.refl _, PatternSafe.transfer e2 ep⟩, ?_,
    fun i hi r node q hq => ?_⟩
  · rw [e3 i hi r, e2]
    split
    · rename_i hc
      obtain ⟨rfl, -⟩ := hc
      exact bf
    · exact hg.2.1 i _ r
  · rw [ev]
    exact MemoCorrect.reseed hm hag hlr bs hl e3
  · rw [e3 i hi r] at hq
    split at hq
    · subst hq
      exact bso
    · exact hms i _ r node q hq

theorem loopPost_memoRes {toks : alloc.vec.Vec token.Token}
    {src : Slice U8} {seeds : Seeds} {m : Memoized} {pos : Usize}
    {rd : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)} {b : Spec.Res Spec.Value}
    {e f : Nat} {s' : Parser} {best : Memo} (ha : LoopAns rd toks.val.length b e b)
    (hf : FinalOk (viewOf s') (memoRes best) b)
    (hm : MemoCorrect (specSrc src) (specToks toks) (addSeed seeds m pos.val b) (viewOf s') s'.memo.val)
    (hs : MemoSolid toks s'.memo.val) :
    LoopPost toks src seeds m pos rd b e f s' (memoRes best) := by
  cases best <;> exact ⟨b, ha, hf, hm, hs⟩

theorem BestOk.initial {toks : alloc.vec.Vec token.Token} {pos : Usize} {nodes : View}
    {best : Memo} {e : Usize} {b : Spec.Res Spec.Value} (h : BestOk toks pos nodes best e b)
    (he : e = pos) : best = .NoMatch := by
  match best, b, h with
  | .NoMatch, .fail, _ => rfl
  | .Matched node q, .ok (.val (.node v)) q', ⟨h1, _, _, h4, _, _, _⟩ =>
    exact absurd h4 (by rw [← h1, he]; exact Nat.lt_irrefl _)

theorem memo_get_seed (s : Parser) (pos : Usize) (m : Memoized) (hp : pos.val < s.memo.val.length)
    (hm : memoAt s.memo.val[pos.val] m = .NoMatch) : memo_get s pos m = ok .NoMatch := by
  have h := memo_get_exact s pos m
  cases he : memo_get s pos m with
  | ret v =>
    rw [he] at h
    rw [((WP.spec_ok v).mp h).1 hp, hm]
  | vis i k => rw [he] at h; exact ((WP.spec_vis i k).mp h).elim
  | div => rw [he] at h; exact (WP.spec_div.mp h).elim

def FirstHit (rd : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value))
    (b : Spec.Res Spec.Value) (e : Nat) : Prop :=
  b = .fail ∨ ∃ t q, q ≤ e ∧ Eventually (fun n => rd n .fail) (.ok t q)

theorem FirstHit.next {rd : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)}
    {b : Spec.Res Spec.Value} {e q : Nat} {t : Spec.PTree Spec.Value}
    (h : FirstHit rd b e) (hev : Eventually (fun n => rd n b) (.ok t q)) (hlt : e < q) :
    FirstHit rd (.ok t q) q := by
  right
  rcases h with rfl | ⟨u, i, hi, hu⟩
  · exact ⟨t, q, Nat.le_refl _, hev⟩
  · exact ⟨u, i, Nat.le_trans hi (Nat.le_of_lt hlt), hu⟩

theorem FirstHit.stop {toks : alloc.vec.Vec token.Token} {pos : Usize} {nodes : View}
    {best : Memo} {e : Usize} {b : Spec.Res Spec.Value} {m : Memoized} {src : List Nat}
    (h : FirstHit (roundOf src (specToks toks) (specRule m) pos.val) b e.val)
    (hb : BestOk toks pos nodes best e b) (hne : e ≠ pos)
    (hn : NoContinuation (specToks toks) m e.val) :
    LoopAns (roundOf src (specToks toks) (specRule m) pos.val) toks.val.length b e.val b := by
  match best, b, hb with
  | .NoMatch, .fail, he =>
    change e.val = pos.val at he
    exact absurd (by scalar_tac) hne
  | .Matched node q, .ok (.val (.node v)) q', ⟨h1, h2, _, _, _, _, _⟩ =>
    subst h1 h2
    rcases h with h | ⟨u, i, hi, n₀, hu⟩
    · cases h
    refine loopAns_stop _ (r := .ok u i) ⟨n₀, fun n hle => ?_⟩ (Nat.not_lt.mpr hi)
    exact (round_stops src _ m pos.val n e.val (.val (.node v)) hn).trans (hu n hle)

theorem grow_loop_step (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (m : Memoized) (pos x : Usize)
    (hp : pos.val < toks.val.length) (hlr : (specRule m).leftRecursive = true)
    (hD : DispatchSpec toks src seeds m pos x) :
    ∀ k (s : Parser) (seeds1 : Seeds) (best : Memo) (bestEnd : Usize) (b : Spec.Res Spec.Value),
      toks.val.length - bestEnd.val < k → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect (specSrc src) (specToks toks) seeds1 (viewOf s) s.memo.val →
      (∀ r i, ¬ (r = m ∧ i = pos.val) → seeds1 r i = seeds r i) →
      MemoSolid toks s.memo.val → BestOk toks pos (viewOf s) best bestEnd b →
      FirstHit (roundOf (specSrc src) (specToks toks) (specRule m) pos.val) b bestEnd.val →
      grow_loop src s pos x m best bestEnd ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧
        Solid toks r ∧ LoopPost toks src seeds m pos
          (roundOf (specSrc src) (specToks toks) (specRule m) pos.val) b bestEnd.val (x.val / 2) s' r ⦄ := by
  intro k
  induction k with
  | zero => intro s seeds1 best bestEnd b hk; exact absurd hk (Nat.not_lt_zero _)
  | succ k ih =>
    intro s seeds1 best bestEnd b hk hg hml hm hag hms hb hhit
    obtain ⟨bf, bs, bh, bso, bfin, ble⟩ := hb.facts
    unfold grow_loop
    step with memo_put_exact s pos m best hg.2.2 (storable_of_fits (toks := toks) hm.1.1 bf)
      as ⟨s1, e1, e2, ep, hv, hl, e3⟩
    obtain ⟨hg1, hw1, hm1, hms1⟩ := put_best hg hm hag hlr hms bf bs bso e1 e2 ep hv hl e3
    step with stop_growth_spec s1 m pos bestEnd as ⟨stop, hstop⟩
    split
    · rename_i hs
      obtain ⟨hne, hn⟩ := hstop hs
      rw [hg1.1] at hn
      have hb1 : BestOk toks pos (viewOf s1) best bestEnd b := hb.grow hw1.2
      obtain ⟨-, -, bh1, -, bfin1, -⟩ := hb1.facts
      step with memo_found_spec best as ⟨r, hr⟩
      subst hr
      exact ⟨hg1, hw1, bh1, bso, loopPost_memoRes (hhit.stop hb hne hn) bfin1 hm1 hms1⟩
    have hfirst : bestEnd = pos → memo_get s1 pos m = ok .NoMatch := by
      intro he
      have hlt : pos.val < s1.memo.val.length := by rw [hl, hml]; exact hp
      apply memo_get_seed s1 pos m hlt
      rw [e3 pos.val hlt m, ite_eq_left ⟨rfl, rfl⟩]
      exact hb.initial he
    have hd := hD s1 b hg1 (by rw [hl]; exact hml) hm1 hms1
    step with next_round_spec src s1 pos x m bestEnd _ hd (fun he hx => by
      rw [first_round_eq src s1 pos x m hx (hfirst he)]
      exact hd) as ⟨s2, r, d1, d2, d3, d4, d5, d6⟩
    have hb2 : BestOk toks pos (viewOf s2) best bestEnd b := hb.grow (by rw [show viewOf s = viewOf s1 by simp only [viewOf, e2]]; exact d2.2)
    obtain ⟨-, -, bh2, -, bfin2, -⟩ := hb2.facts
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err err =>
        simp only [unbranch] at hcf
        subst hcf
        step*
        subst_vars
        refine ⟨d1, hw1.trans d2, trivial, trivial, ?_⟩
        cases err with
        | InvalidSyntax _ => exact loopAns_error _ d6
        | TooDeep o => exact loopNone_here _ d6
        | TooLarge => exact d6
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step*
        subst_vars
        exact ⟨d1, hw1.trans d2, bh2, bso, loopPost_memoRes (loopAns_stop _ d6 trivial) bfin2 d5.1 d5.2⟩
      | some hit =>
        simp only []
        obtain ⟨v, hev, hmv⟩ := d6
        split
        · rename_i hgt
          have hb' : BestOk toks pos (viewOf s2) (.Matched hit.value hit.«end») hit.«end»
              (.ok (.val (.node v)) hit.«end».val) :=
            ⟨rfl, rfl, hmv, by scalar_tac, d3.2.1, d3.2.2, d4⟩
          have hk' : toks.val.length - hit.«end».val < k := by have := d3.2.1; scalar_tac
          step with ih s2 (addSeed seeds m pos.val b) _ _ _ hk' d1 (by rw [d2.1, hl]; exact hml) d5.1
            (fun r i hc => by simp only [addSeed]; rw [ite_eq_right_iff.mpr (fun h => absurd ⟨h.1, h.2⟩ hc)]) d5.2 hb' (hhit.next hev (by scalar_tac)) as
            ⟨r3, s3, f1, f2, f3, f4, f5⟩
          refine ⟨f1, hw1.trans (d2.trans f2), f3, f4, ?_⟩
          have hq : bestEnd.val < hit.«end».val := by scalar_tac
          match r3, f5 with
          | .Ok o, ⟨final, fa, ff, fm, fs⟩ => exact ⟨final, loopAns_next _ hev hq d3.2.1 fa, ff, fm, fs⟩
          | .Err (.InvalidSyntax _), f5 => exact loopAns_next _ hev hq d3.2.1 f5
          | .Err (.TooDeep _), f5 =>
            exact loopNone_next _ (roundOf_mono _ _ _ _) hev hq f5
          | .Err .TooLarge, f5 => exact f5
        · rename_i hle
          step*
          subst_vars
          refine ⟨d1, hw1.trans d2, bh2, bso, loopPost_memoRes (loopAns_stop _ hev ?_) bfin2 d5.1 d5.2⟩
          simp only [Stops]
          scalar_tac

theorem MemoCorrect.unseed {src : List Nat}
    {toks : List Spec.Tok} {seeds : Seeds} {nodes : View} {memo : List LogicalRow}
    {m : Memoized} {pos : Nat} {final : Spec.Res Spec.Value}
    (hm : MemoCorrect src toks (addSeed seeds m pos final) nodes memo) (hnone : seeds m pos = none)
    (ha : ∀ e, SeedOk nodes final e → EntryOk src toks nodes m pos e) :
    MemoCorrect src toks seeds nodes memo := by
  refine ⟨⟨hm.1.1, fun r i b hb => ?_⟩, fun i hi r => ?_⟩
  · apply hm.1.2 r i b
    simp only [addSeed]
    split
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      rw [hnone] at hb
      cases hb
    · exact hb
  · have h2 := hm.2 i hi r
    simp only [addSeed] at h2
    by_cases hc : r = m ∧ i = pos
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [and_self, ↓reduceIte] at h2
      rw [hnone]
      exact ha _ h2
    · simp only [hc, ↓reduceIte] at h2
      exact h2

theorem specToks_length (toks : alloc.vec.Vec token.Token) :
    (specToks toks).length = toks.val.length := by
  simp [specToks]

theorem specAns_of_loop {src : List Nat}
    {toks : List Spec.Tok} {r : Spec.Rule} {p : Nat} {final : Spec.Res Spec.Value}
    (hgl : Spec.pythonGrammar.leftRec r = true)
    (h : LoopAns (roundOf src toks r p) toks.length .fail p final) :
    SpecAns src toks r p final.outcome := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀ + 1, fun n hn' => ?_⟩
  obtain ⟨n', rfl, hle⟩ := succ_of_le hn'
  simp [Spec.parseRule, run_leftRec src toks hgl, hn n' (toks.length + 1) hle (by scalar_tac)]

theorem none_of_loop {src : List Nat}
    {toks : List Spec.Tok} {r : Spec.Rule} {p f : Nat}
    (hgl : Spec.pythonGrammar.leftRec r = true) (h : LoopNone (roundOf src toks r p) f .fail p) :
    Spec.parseRule Spec.pythonGrammar src toks ((2 * f + 2) / 2) r p = none := by
  have he : (2 * f + 2) / 2 = f + 1 := by scalar_tac
  simp [he, Spec.parseRule, run_leftRec src toks hgl, h (toks.length + 1)]

theorem final_facts {src : List Nat}
    {toks : List Spec.Tok} {m : Memoized} {p : Nat} {nodes : View} {final : Spec.Res Spec.Value}
    {o : Option (Hit tree.NodeId)} {fuel : Nat}
    (ha : SpecAns src toks (specRule m) p final.outcome) (hf : FinalOk nodes (.Ok o) final) :
    Agrees src toks (specRule m) p fuel nodes (.Ok o) ∧
      ∀ e, SeedOk nodes final e → EntryOk src toks nodes m p e := by
  match o, final, hf with
  | none, .fail, _ =>
    refine ⟨ha, fun e he => ?_⟩
    match e, he with
    | .NoMatch, _ => exact ha
  | some hit, .ok (.val (.node v)) q, ⟨h1, h2⟩ =>
    refine ⟨⟨v, by rw [h1]; exact ha, h2⟩, fun e he => ?_⟩
    match e, he with
    | .Matched node q', ⟨h3, h4⟩ => exact ⟨v, by rw [h3]; exact ha, h4⟩

theorem left_recursive_step 
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds) (m : Memoized) (s : Parser)
    (pos x : Usize) (hlr : (specRule m).leftRecursive = true)
    (hgl : Spec.pythonGrammar.leftRec (specRule m) = true)
    (hfit : SeedsFit (specRule m) seeds pos.val) (hg : Good toks s)
    (hp : pos.val < toks.val.length) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hD : DispatchSpec toks src seeds m pos x) :
    left_recursive src s pos x m ⦃ r s' =>
      RulePost toks src seeds (specRule m) pos ((x.val + 1) / 2) s r s' ⦄ := by
  have hseed : seeds m pos.val = none := SeedsFit.none_at hfit (Nat.lt_irrefl _)
  have hl : pos.val < s.memo.val.length := by rw [hml]; exact hp
  unfold left_recursive
  step with memo_get_exact as ⟨mm, hm1, hm2⟩
  have hmm := hm1 hl
  subst hmm
  split
  · rename_i hu
    unfold grow
    step with grow_loop_step toks src seeds m pos x hp hlr hD (toks.val.length - pos.val + 1) s seeds
      .NoMatch pos .fail (by scalar_tac) hg hml hm (fun _ _ _ => rfl) hms rfl (Or.inl rfl) as
      ⟨r, s', g1, g2, g3, g4, g5⟩
    refine ⟨g1, g2, g3, g4, ?_⟩
    match r, g5 with
    | .Ok o, ⟨final, fa, ff, fm, fs⟩ =>
      have ha := specAns_of_loop hgl (by rw [specToks_length]; exact fa)
      obtain ⟨h1, h2⟩ := final_facts (fuel := (x.val + 1) / 2) ha ff
      exact ⟨fm.unseed hseed h2, h1, fs⟩
    | .Err (.InvalidSyntax _), f5 => exact ⟨trivial, specAns_of_loop (final := .error) hgl (by rw [specToks_length]; exact f5), trivial⟩
    | .Err (.TooDeep _), f5 =>
      refine ⟨trivial, ?_, trivial⟩
      simp only [Agrees]
      cases hxe : (x.val + 1) / 2 with
      | zero => exact parseRule_zero _ _ _ _
      | succ f =>
        have h1 := loopNone_le _ (roundOf_mono _ _ _ _) (f' := f) (by scalar_tac) f5
        have h2 := none_of_loop hgl h1
        have he : (2 * f + 2) / 2 = f + 1 := by scalar_tac
        rw [he] at h2
        exact h2
    | .Err .TooLarge, f5 => exact ⟨trivial, f5, trivial⟩
  · rename_i hn
    have he := hm.2 pos.val hl m
    rw [hseed, hn] at he
    step*
    subst_vars
    exact ⟨hg, Grow.refl s, trivial, trivial, hm, he, hms⟩
  · rename_i node e hn
    have he := hm.2 pos.val hl m
    rw [hseed, hn] at he
    have hfit' := hg.2.1 pos.val hl m
    rw [hn] at hfit'
    have hsol := hms pos.val hl m node e hn
    step*
    subst_vars
    rw [hn]
    exact ⟨hg, Grow.refl s, hitOk_memoRes hfit', hsol, hm, he, hms⟩

end seedbed_python.parser
