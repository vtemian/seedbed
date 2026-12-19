import Proofs.Parser.Binary
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem BestOk.lt {toks : alloc.vec.Vec token.Token} {pos : Usize} {nodes : View} {best : Memo}
    {e : Usize} {b : Spec.Res Spec.Value} (h : BestOk toks pos nodes best e b) :
    ∀ t q, b = .ok t q → pos.val < q := by
  intro t q' hb
  subst hb
  cases best with
  | Unknown => exact absurd h (by simp [BestOk])
  | NoMatch => exact absurd h (by simp [BestOk])
  | Matched node q =>
    cases t with
    | val v =>
      cases v with
      | node v =>
        obtain ⟨-, h2, -, h4, -⟩ := h
        rw [← h2]
        exact h4
      | _ => exact absurd h (by simp [BestOk])
    | _ => exact absurd h (by simp [BestOk])

def RoundAgreesW (z : Prop) (rd : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value))
    (b : Spec.Res Spec.Value) (f : Nat) (nodes : View)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) : Prop :=
  match r with
  | .Err (.TooDeep _) => z ∨ rd f b = none
  | r => RoundAgrees rd b f nodes r

theorem RoundAgreesW.of_agrees {z : Prop} {rd : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)}
    {b : Spec.Res Spec.Value} {f : Nat} {nodes : View}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (h : RoundAgrees rd b f nodes r) : RoundAgreesW z rd b f nodes r := by
  match r with
  | .Ok o => exact h
  | .Err (.InvalidSyntax _) => exact h
  | .Err (.TooDeep _) => exact Or.inr h
  | .Err .TooLarge => exact h

def LoopPostW (z : Prop) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (m : Memoized) (pos : Usize)
    (rd : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)) (b : Spec.Res Spec.Value)
    (e f : Nat) (s' : Parser)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) : Prop :=
  match r with
  | .Err (.TooDeep _) => z ∨ LoopNone rd f b e
  | r => LoopPost toks src seeds m pos rd b e f s' r

theorem LoopPostW.of_post {z : Prop} {toks : alloc.vec.Vec token.Token}
    {src : Slice U8} {seeds : Seeds} {m : Memoized} {pos : Usize}
    {rd : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)} {b : Spec.Res Spec.Value}
    {e f : Nat} {s' : Parser}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (h : LoopPost toks src seeds m pos rd b e f s' r) : LoopPostW z toks src seeds m pos rd b e f s' r := by
  match r with
  | .Ok o => exact h
  | .Err (.InvalidSyntax _) => exact h
  | .Err (.TooDeep _) => exact Or.inr h
  | .Err .TooLarge => exact h

def DispatchSpecW (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (m : Memoized) (pos x : Usize) : Prop :=
  ∀ s b, (x.val = 0 → b = .fail) → (∀ t q, b = .ok t q → pos.val < q) → Good toks s → s.memo.val.length = toks.val.length →
    MemoCorrect (specSrc src) (specToks toks) (addSeed seeds m pos.val b) (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    memo_dispatch src s pos x m ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧
      Solid toks r ∧ IfOk r (MemoCorrect (specSrc src) (specToks toks) (addSeed seeds m pos.val b)
        (viewOf s') s'.memo.val ∧ MemoSolid toks s'.memo.val) ∧
      RoundAgreesW (x.val = 0) (roundOf (specSrc src) (specToks toks) (specRule m) pos.val) b (x.val / 2)
        (viewOf s') r ∧ (x.val = 0 → ∃ o, r = .Err (.TooDeep o)) ⦄

def DispatchSpecG (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (m : Memoized) (pos x : Usize) : Prop :=
  ∀ s b, (x.val = 0 → b = .fail) → (∀ t q, b = .ok t q → pos.val < q) → Good toks s → s.memo.val.length = toks.val.length →
    MemoCorrect (specSrc src) (specToks toks) (addSeed seeds m pos.val b) (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    memo_dispatch src s pos x m ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧
      Solid toks r ∧ IfOk r (MemoCorrect (specSrc src) (specToks toks) (addSeed seeds m pos.val b)
        (viewOf s') s'.memo.val ∧ MemoSolid toks s'.memo.val) ∧
      RoundAgrees (roundOf (specSrc src) (specToks toks) (specRule m) pos.val) b (x.val / 2)
        (viewOf s') r ∧ (x.val = 0 → ∃ o, r = .Err (.TooDeep o)) ⦄

theorem DispatchSpecG.weak {toks : alloc.vec.Vec token.Token}
    {src : Slice U8} {seeds : Seeds} {m : Memoized} {pos x : Usize}
    (h : DispatchSpecG toks src seeds m pos x) : DispatchSpecW toks src seeds m pos x := by
  intro s b hz hlt hg hml hm hms
  refine WP.spec_mono (h s b hz hlt hg hml hm hms) ?_
  rintro ⟨r, s'⟩ ⟨a1, a2, a3, a4, a5, a6, a7⟩
  exact ⟨a1, a2, a3, a4, a5, RoundAgreesW.of_agrees a6, a7⟩

theorem grow_loop_stepW (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (m : Memoized) (pos x : Usize)
    (hp : pos.val < toks.val.length) (hlr : (specRule m).leftRecursive = true)
    (hD : DispatchSpecW toks src seeds m pos x) :
    ∀ k (s : Parser) (seeds1 : Seeds) (best : Memo) (bestEnd : Usize) (b : Spec.Res Spec.Value),
      (x.val = 0 → b = .fail) → toks.val.length - bestEnd.val < k → Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect (specSrc src) (specToks toks) seeds1 (viewOf s) s.memo.val →
      (∀ r i, ¬ (r = m ∧ i = pos.val) → seeds1 r i = seeds r i) →
      MemoSolid toks s.memo.val → BestOk toks pos (viewOf s) best bestEnd b →
      FirstHit (roundOf (specSrc src) (specToks toks) (specRule m) pos.val) b bestEnd.val →
      grow_loop src s pos x m best bestEnd ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧
        Solid toks r ∧ LoopPostW (x.val = 0) toks src seeds m pos
          (roundOf (specSrc src) (specToks toks) (specRule m) pos.val) b bestEnd.val (x.val / 2) s' r ⦄ := by
  intro k
  induction k with
  | zero => intro s seeds1 best bestEnd b hz hk; exact absurd hk (Nat.not_lt_zero _)
  | succ k ih =>
    intro s seeds1 best bestEnd b hz hk hg hml hm hag hms hb hhit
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
      exact ⟨hg1, hw1, bh1, bso, LoopPostW.of_post (loopPost_memoRes (hhit.stop hb hne hn) bfin1 hm1 hms1)⟩
    have hfirst : bestEnd = pos → memo_get s1 pos m = ok .NoMatch := by
      intro he
      have hlt : pos.val < s1.memo.val.length := by rw [hl, hml]; exact hp
      apply memo_get_seed s1 pos m hlt
      rw [e3 pos.val hlt m, ite_eq_left ⟨rfl, rfl⟩]
      exact hb.initial he
    have hd := hD s1 b hz (hb.lt) hg1 (by rw [hl]; exact hml) hm1 hms1
    step with next_round_spec src s1 pos x m bestEnd _ hd (fun he hx => by
      rw [first_round_eq src s1 pos x m hx (hfirst he)]
      exact hd) as ⟨s2, r, d1, d2, d3, d4, d5, d6, d7⟩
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
        | TooDeep o =>
          have d6' : x.val = 0 ∨ roundOf (specSrc src) (specToks toks) (specRule m) pos.val (x.val / 2) b = none := d6
          rcases d6' with h | h
          · exact Or.inl h
          · exact Or.inr (loopNone_here _ h)
        | TooLarge => exact d6
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step*
        subst_vars
        exact ⟨d1, hw1.trans d2, bh2, bso, LoopPostW.of_post (loopPost_memoRes (loopAns_stop _ d6 trivial) bfin2 d5.1 d5.2)⟩
      | some hit =>
        simp only []
        obtain ⟨v, hev, hmv⟩ := d6
        split
        · rename_i hgt
          have hb' : BestOk toks pos (viewOf s2) (.Matched hit.value hit.«end») hit.«end»
              (.ok (.val (.node v)) hit.«end».val) :=
            ⟨rfl, rfl, hmv, by scalar_tac, d3.2.1, d3.2.2, d4⟩
          have hk' : toks.val.length - hit.«end».val < k := by have := d3.2.1; scalar_tac
          step with ih s2 (addSeed seeds m pos.val b) _ _ _ (fun h0 => absurd (d7 h0) (by rintro ⟨o, ho⟩; cases ho)) hk' d1 (by rw [d2.1, hl]; exact hml) d5.1
            (fun r i hc => by simp only [addSeed]; rw [ite_eq_right_iff.mpr (fun h => absurd ⟨h.1, h.2⟩ hc)]) d5.2 hb' (hhit.next hev (by scalar_tac)) as
            ⟨r3, s3, f1, f2, f3, f4, f5⟩
          refine ⟨f1, hw1.trans (d2.trans f2), f3, f4, ?_⟩
          have hq : bestEnd.val < hit.«end».val := by scalar_tac
          match r3, f5 with
          | .Ok o, ⟨final, fa, ff, fm, fs⟩ => exact ⟨final, loopAns_next _ hev hq d3.2.1 fa, ff, fm, fs⟩
          | .Err (.InvalidSyntax _), f5 => exact loopAns_next _ hev hq d3.2.1 f5
          | .Err (.TooDeep _), f5 =>
            rcases (f5 : x.val = 0 ∨ _) with h | h
            · exact Or.inl h
            · exact Or.inr (loopNone_next _ (roundOf_mono _ _ _ _) hev hq h)
          | .Err .TooLarge, f5 => exact f5
        · rename_i hle
          step*
          subst_vars
          refine ⟨d1, hw1.trans d2, bh2, bso, LoopPostW.of_post (loopPost_memoRes (loopAns_stop _ hev ?_) bfin2 d5.1 d5.2)⟩
          simp only [Stops]
          scalar_tac

theorem left_recursive_stepW 
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds) (m : Memoized) (s : Parser)
    (pos x : Usize) (hlr : (specRule m).leftRecursive = true)
    (hgl : Spec.pythonGrammar.leftRec (specRule m) = true)
    (hfit : SeedsFit (specRule m) seeds pos.val) (hg : Good toks s)
    (hp : pos.val < toks.val.length) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hD : DispatchSpecW toks src seeds m pos x) :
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
    step with grow_loop_stepW toks src seeds m pos x hp hlr hD (toks.val.length - pos.val + 1) s seeds
      .NoMatch pos .fail (fun _ => rfl) (by scalar_tac) hg hml hm (fun _ _ _ => rfl) hms rfl (Or.inl rfl) as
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
        have f5' : x.val = 0 ∨ LoopNone (roundOf (specSrc src) (specToks toks) (specRule m) pos.val) (x.val / 2) .fail pos.val := f5
        have f5'' : LoopNone (roundOf (specSrc src) (specToks toks) (specRule m) pos.val) (x.val / 2) .fail pos.val := by
          rcases f5' with h | h
          · exfalso
            rw [h] at hxe
            simp at hxe
          · exact h
        have h1 := loopNone_le _ (roundOf_mono _ _ _ _) (f' := f) (by scalar_tac) f5''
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

theorem lr_stepW (M : Memoized) 
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize)
    (hlr : (specRule M).leftRecursive = true) (hgl : Spec.pythonGrammar.leftRec (specRule M) = true)
    (hD : ∀ seeds pos x, EndsEof toks → SeedsFit (specRule M) seeds pos.val →
      pos.val < toks.val.length → x.val + 1 = b.val → DispatchSpecW toks src seeds M pos x) :
    RuleSpec toks src (specRule M) (parseLR M) b := by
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
      exact left_recursive_stepW toks src seeds M s pos x hlr hgl hfit hg hp hml hm hms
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
        exact parseRule_zero _ _ _ _

theorem lr_stepG (M : Memoized) 
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize)
    (hlr : (specRule M).leftRecursive = true) (hgl : Spec.pythonGrammar.leftRec (specRule M) = true)
    (hD : ∀ seeds pos x, EndsEof toks → SeedsFit (specRule M) seeds pos.val →
      pos.val < toks.val.length → x.val + 1 = b.val → DispatchSpecG toks src seeds M pos x) :
    RuleSpec toks src (specRule M) (parseLR M) b :=
  lr_stepW M toks src b hlr hgl (fun seeds pos x he hfit hp hx => (hD seeds pos x he hfit hp hx).weak)

end seedbed_python.parser
