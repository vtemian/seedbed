import Spec.PegLemmas
import Spec.Actions

namespace Spec

section

variable {R : Type}

mutual

def Peg.mayStay (e : Peg R) : Bool :=
  match e with
  | .tok _ => false
  | .soft _ => false
  | .forced _ => false
  | .cut => true
  | .ref _ => true
  | .seq items => Peg.allStay items
  | .choice alts => Peg.anyStay alts
  | .opt _ => true
  | .star _ => true
  | .plus e => e.mayStay
  | .gather _ e => e.mayStay
  | .ahead _ => true
  | .notAhead _ => true
termination_by structural e

def Peg.allStay (items : List (Peg R)) : Bool :=
  match items with
  | [] => true
  | e :: rest => e.mayStay && Peg.allStay rest
termination_by structural items

def Peg.anyStay (alts : List (Peg R)) : Bool :=
  match alts with
  | [] => false
  | e :: rest => e.mayStay || Peg.anyStay rest
termination_by structural alts

end

mutual

def Peg.leftCalls (e : Peg R) : List R :=
  match e with
  | .tok _ => []
  | .soft _ => []
  | .forced _ => []
  | .cut => []
  | .ref r => [r]
  | .seq items => Peg.leftCallsSeq items
  | .choice alts => Peg.leftCallsAlts alts
  | .opt e => e.leftCalls
  | .star e => e.leftCalls
  | .plus e => e.leftCalls
  | .gather sep e => e.leftCalls ++ (if e.mayStay then sep.leftCalls else [])
  | .ahead e => e.leftCalls
  | .notAhead e => e.leftCalls
termination_by structural e

def Peg.leftCallsSeq (items : List (Peg R)) : List R :=
  match items with
  | [] => []
  | e :: rest => e.leftCalls ++ (if e.mayStay then Peg.leftCallsSeq rest else [])
termination_by structural items

def Peg.leftCallsAlts (alts : List (Peg R)) : List R :=
  match alts with
  | [] => []
  | e :: rest => e.leftCalls ++ Peg.leftCallsAlts rest
termination_by structural alts

end

def seedAt (leftRec : R → Bool) (leader : R → Option R) (r : R) (b : Bool) (x : R) [DecidableEq R] :
    Bool :=
  (leftRec r && decide (x = r)) || (b && decide (leader r = some x))

def modeAfter [DecidableEq R] (leftRec : R → Bool) (leader : R → Option R) (r : R) (b : Bool) (x : R) :
    Bool :=
  match leader x with
  | none => false
  | some m => seedAt leftRec leader r b m

def RankStep [DecidableEq R] (body : R → Peg R) (leftRec : R → Bool) (leader : R → Option R)
    (rank : R → Bool → Nat) (r : R) (b : Bool) : Bool :=
  (body r).leftCalls.all fun x =>
    seedAt leftRec leader r b x || decide (rank x (modeAfter leftRec leader r b x) < rank r b)

def seeded {V : Type} [DecidableEq R] (leader : R → Option R) (seeds : Seeds R V) (r : R) (p : Nat) :
    Bool :=
  match leader r with
  | none => false
  | some l => (seedFor seeds l p).isSome

end

def Adv {V : Type} (p : Nat) (o : Option (Res V)) : Prop := ∀ t q, o = some (.ok t q) → p < q

theorem Adv.widen {V : Type} {len p q : Nat} {o : Option (Res V)} (hpq : p < q) (h : Fits len q o) :
    Adv p o :=
  fun t q' ho => Nat.lt_of_lt_of_le hpq (h _ ho t q' rfl).1

theorem isSome_bind {α β : Type} {o : Option α} {k : α → Option β} (ho : o.isSome = true)
    (hk : ∀ a, o = some a → (k a).isSome = true) : (o.bind k).isSome = true := by
  cases o with
  | none => simp at ho
  | some a => exact hk a rfl

theorem afterSep_some {V : Type} {s : Option (Res V)} {k : Nat → Option (Res V)}
    (hs : s.isSome = true) (hk : ∀ t q, s = some (.ok t q) → (k q).isSome = true) :
    (afterSep s k).isSome = true := by
  unfold afterSep
  apply isSome_bind hs
  intro a ha
  cases a with
  | ok t q => exact hk t q ha
  | error => rfl
  | fail => rfl
  | cutFail => rfl

theorem plusRes_ok {V : Type} {r : Res V} {t : PTree V} {q : Nat} (h : plusRes r = .ok t q) :
    r = .ok t q := by
  unfold plusRes at h
  split at h
  · cases h
  · exact h

theorem iterate_some {V : Type} {len p0 : Nat} {step : Nat → Option (Res V)}
    (hs : ∀ q, q ≤ len → Fits len q (step q))
    (hsome : ∀ q, p0 ≤ q → q ≤ len → (step q).isSome = true) :
    ∀ k p acc, p0 ≤ p → p ≤ len → len - p < k → (iterate step k p acc).isSome = true := by
  intro k
  induction k with
  | zero => intro p acc _ _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ k ih =>
    intro p acc hp0 hp hk
    simp only [iterate]
    apply isSome_bind (hsome p hp0 hp)
    intro a ha
    cases a with
    | ok t q =>
      by_cases hpq : p < q
      · simp only [hpq, ↓reduceIte]
        have hq := (hs p hp _ ha t q rfl).2
        have hlt : len - q < len - p := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hpq hq) hpq
        exact ih q _ (Nat.le_trans hp0 (Nat.le_of_lt hpq)) hq
          (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hk))
      · simp only [hpq, ↓reduceIte, Option.isSome_some]
    | error => rfl
    | fail => rfl
    | cutFail => rfl

theorem growLoop_some {V : Type} {len p : Nat} {round : Res V → Option (Res V)}
    (hr : ∀ b, ResFits len p b → Fits len p (round b))
    (hsome : ∀ b, ResFits len p b → (round b).isSome = true) :
    ∀ k best e, ResFits len p best → e ≤ len → len - e < k →
      (growLoop round k best e).isSome = true := by
  intro k
  induction k with
  | zero => intro best e _ _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ k ih =>
    intro best e hb he hk
    simp only [growLoop]
    apply isSome_bind (hsome best hb)
    intro a ha
    cases a with
    | ok t q =>
      by_cases heq : e < q
      · simp only [heq, ↓reduceIte]
        have hq := (hr best hb _ ha t q rfl).2
        have hlt : len - q < len - e := Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le heq hq) heq
        exact ih _ q (hr best hb _ ha) hq (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hk))
      · simp only [heq, ↓reduceIte, Option.isSome_some]
    | error => rfl
    | fail => rfl
    | cutFail => rfl

section

variable {R V : Type} [DecidableEq R] (src : List Nat) (toks : List Tok)

def Reach (call : Nat → R → Option (Res V)) (seeds : Seeds R V) (p : Nat) (left : List R) : Prop :=
  ∀ q r, p ≤ q → q ≤ toks.length → (q = p → r ∈ left) → seedFor seeds r q = none →
    (call q r).isSome = true

theorem Reach.up {call : Nat → R → Option (Res V)} {seeds : Seeds R V} {p q : Nat}
    {left left' : List R} (hpq : p ≤ q) (h : q = p → ∀ r, r ∈ left' → r ∈ left)
    (hr : Reach toks call seeds p left) : Reach toks call seeds q left' := by
  intro q' r hq' hq'n hleft hseed
  apply hr q' r (Nat.le_trans hpq hq') hq'n _ hseed
  intro hqp
  have hqq : q = p := Nat.le_antisymm (hqp ▸ hq') hpq
  have hq'q : q' = q := hqp.trans hqq.symm
  exact h hqq r (hleft hq'q)

mutual

theorem exec_adv {call : Nat → R → Option (Res V)}
    (hc : ∀ q r, q ≤ toks.length → Fits toks.length q (call q r)) {seeds : Seeds R V}
    (hs : SeedFits toks.length seeds) (e : Peg R) (p : Nat) (hp : p ≤ toks.length)
    (he : e.mayStay = false) : Adv p (exec src toks call seeds e p) :=
  match e with
  | .tok k => by
    intro t q h
    simp only [exec, Option.some.injEq] at h
    split at h
    · cases h; exact Nat.lt_succ_self p
    · cases h
  | .soft w => by
    intro t q h
    simp only [exec, Option.some.injEq] at h
    split at h
    · cases h; exact Nat.lt_succ_self p
    · cases h
  | .forced k => by
    intro t q h
    simp only [exec, Option.some.injEq] at h
    split at h
    · cases h; exact Nat.lt_succ_self p
    · cases h
  | .cut => by simp [Peg.mayStay] at he
  | .ref _ => by simp [Peg.mayStay] at he
  | .opt _ => by simp [Peg.mayStay] at he
  | .star _ => by simp [Peg.mayStay] at he
  | .ahead _ => by simp [Peg.mayStay] at he
  | .notAhead _ => by simp [Peg.mayStay] at he
  | .seq items => by
    simp only [exec]
    exact execSeq_adv hc hs items false [] p hp (by simpa only [Peg.mayStay] using he)
  | .choice alts => by
    simp only [exec]
    exact execChoice_adv hc hs alts 0 p hp (by simpa only [Peg.mayStay] using he)
  | .plus e => by
    have he' : e.mayStay = false := by simpa only [Peg.mayStay] using he
    intro t q h
    simp only [exec, iterate] at h
    cases hx : exec src toks call seeds e p with
    | none => rw [hx] at h; cases h
    | some a =>
      rw [hx] at h
      cases a with
      | ok t' q' =>
        have hq' := exec_adv hc hs e p hp he' t' q' hx
        simp only [Option.bind_some, hq', ↓reduceIte, List.nil_append] at h
        cases hi : iterate (fun q => exec src toks call seeds e q) toks.length q' [t'] with
        | none => rw [hi] at h; cases h
        | some r =>
          rw [hi] at h
          simp only [Option.map_some, Option.some.injEq] at h
          have hok := plusRes_ok h
          have hf := iterate_fits (fun q hq => exec_fits src toks hc hs e q hq) toks.length q' [t']
            (exec_fits src toks hc hs e p hp _ hx t' q' rfl).2 r hi t q hok
          exact Nat.lt_of_lt_of_le hq' hf.1
      | error => simp [plusRes] at h
      | fail => simp [plusRes] at h
      | cutFail => simp [plusRes] at h
  | .gather sep e => by
    have he' : e.mayStay = false := by simpa only [Peg.mayStay] using he
    intro t q h
    simp only [exec] at h
    cases hx : exec src toks call seeds e p with
    | none => rw [hx] at h; cases h
    | some a =>
      rw [hx] at h
      cases a with
      | ok t' q' =>
        have hq' := exec_adv hc hs e p hp he' t' q' hx
        simp only [Option.bind_some] at h
        have hf := iterate_fits
          (fun q hq => afterSep_fits (exec_fits src toks hc hs sep q hq)
            (fun q' _ hq' => exec_fits src toks hc hs e q' hq')) (toks.length + 1) q' [t']
          (exec_fits src toks hc hs e p hp _ hx t' q' rfl).2 _ h t q rfl
        exact Nat.lt_of_lt_of_le hq' hf.1
      | error => simp at h
      | fail => simp at h
      | cutFail => simp at h
termination_by structural e

theorem execSeq_adv {call : Nat → R → Option (Res V)}
    (hc : ∀ q r, q ≤ toks.length → Fits toks.length q (call q r)) {seeds : Seeds R V}
    (hs : SeedFits toks.length seeds) (items : List (Peg R)) (cut : Bool) (acc : List (PTree V))
    (p : Nat) (hp : p ≤ toks.length) (he : Peg.allStay items = false) :
    Adv p (execSeq src toks call seeds items cut acc p) :=
  match items with
  | [] => by simp [Peg.allStay] at he
  | e :: rest => by
    intro t q h
    simp only [execSeq] at h
    cases hx : exec src toks call seeds e p with
    | none => rw [hx] at h; cases h
    | some a =>
      rw [hx] at h
      cases a with
      | ok t' q' =>
        simp only [Option.bind_some] at h
        have hq' := exec_fits src toks hc hs e p hp _ hx t' q' rfl
        cases hm : e.mayStay with
        | false =>
          have hlt := exec_adv hc hs e p hp hm t' q' hx
          have hf := execSeq_fits src toks hc hs rest _ _ q' hq'.2 _ h t q rfl
          exact Nat.lt_of_lt_of_le hlt hf.1
        | true =>
          have hrest : Peg.allStay rest = false := by
            simpa only [Peg.allStay, hm, Bool.true_and] using he
          exact Nat.lt_of_le_of_lt hq'.1 (execSeq_adv hc hs rest _ _ q' hq'.2 hrest t q h)
      | error => simp at h
      | fail => cases cut <;> simp at h
      | cutFail => cases cut <;> simp at h
termination_by structural items

theorem execChoice_adv {call : Nat → R → Option (Res V)}
    (hc : ∀ q r, q ≤ toks.length → Fits toks.length q (call q r)) {seeds : Seeds R V}
    (hs : SeedFits toks.length seeds) (alts : List (Peg R)) (i : Nat) (p : Nat)
    (hp : p ≤ toks.length) (he : Peg.anyStay alts = false) :
    Adv p (execChoice src toks call seeds alts i p) :=
  match alts with
  | [] => by intro t q h; simp [execChoice] at h
  | a :: rest => by
    have ha : a.mayStay = false ∧ Peg.anyStay rest = false := by
      simpa only [Peg.anyStay, Bool.or_eq_false_iff] using he
    intro t q h
    simp only [execChoice] at h
    cases hx : exec src toks call seeds a p with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      cases x with
      | ok t' q' =>
        simp only [Option.bind_some, Option.some.injEq, Res.ok.injEq] at h
        rw [← h.2]
        exact exec_adv hc hs a p hp ha.1 t' q' hx
      | error => simp at h
      | fail => exact execChoice_adv hc hs rest _ p hp ha.2 t q h
      | cutFail => simp at h
termination_by structural alts

end

mutual

theorem exec_advW {adv : R → Bool} {call : Nat → R → Option (Res V)}
    (hc : ∀ q r, q ≤ toks.length → Fits toks.length q (call q r))
    (hca : ∀ q r, q ≤ toks.length → adv r = true → Adv q (call q r)) {seeds : Seeds R V}
    (hs : SeedFits toks.length seeds)
    (hsa : ∀ r q s, seedFor seeds r q = some s → Adv q (some s)) (e : Peg R) (p : Nat) (hp : p ≤ toks.length)
    (he : e.mayStayW adv = false) : Adv p (exec src toks call seeds e p) :=
  match e with
  | .tok k => by
    intro t q h
    simp only [exec, Option.some.injEq] at h
    split at h
    · cases h; exact Nat.lt_succ_self p
    · cases h
  | .soft w => by
    intro t q h
    simp only [exec, Option.some.injEq] at h
    split at h
    · cases h; exact Nat.lt_succ_self p
    · cases h
  | .forced k => by
    intro t q h
    simp only [exec, Option.some.injEq] at h
    split at h
    · cases h; exact Nat.lt_succ_self p
    · cases h
  | .cut => by simp [Peg.mayStayW] at he
  | .ref r => by
    have ha : adv r = true := by simpa [Peg.mayStayW] using he
    simp only [exec]
    cases hseed : seedFor seeds r p with
    | some s => exact hsa r p s hseed
    | none => exact hca p r hp ha
  | .opt _ => by simp [Peg.mayStayW] at he
  | .star _ => by simp [Peg.mayStayW] at he
  | .ahead _ => by simp [Peg.mayStayW] at he
  | .notAhead _ => by simp [Peg.mayStayW] at he
  | .seq items => by
    simp only [exec]
    exact execSeq_advW hc hca hs hsa items false [] p hp (by simpa only [Peg.mayStayW] using he)
  | .choice alts => by
    simp only [exec]
    exact execChoice_advW hc hca hs hsa alts 0 p hp (by simpa only [Peg.mayStayW] using he)
  | .plus e => by
    have he' : e.mayStayW adv = false := by simpa only [Peg.mayStayW] using he
    intro t q h
    simp only [exec, iterate] at h
    cases hx : exec src toks call seeds e p with
    | none => rw [hx] at h; cases h
    | some a =>
      rw [hx] at h
      cases a with
      | ok t' q' =>
        have hq' := exec_advW hc hca hs hsa e p hp he' t' q' hx
        simp only [Option.bind_some, hq', ↓reduceIte, List.nil_append] at h
        cases hi : iterate (fun q => exec src toks call seeds e q) toks.length q' [t'] with
        | none => rw [hi] at h; cases h
        | some r =>
          rw [hi] at h
          simp only [Option.map_some, Option.some.injEq] at h
          have hok := plusRes_ok h
          have hf := iterate_fits (fun q hq => exec_fits src toks hc hs e q hq) toks.length q' [t']
            (exec_fits src toks hc hs e p hp _ hx t' q' rfl).2 r hi t q hok
          exact Nat.lt_of_lt_of_le hq' hf.1
      | error => simp [plusRes] at h
      | fail => simp [plusRes] at h
      | cutFail => simp [plusRes] at h
  | .gather sep e => by
    have he' : e.mayStayW adv = false := by simpa only [Peg.mayStayW] using he
    intro t q h
    simp only [exec] at h
    cases hx : exec src toks call seeds e p with
    | none => rw [hx] at h; cases h
    | some a =>
      rw [hx] at h
      cases a with
      | ok t' q' =>
        have hq' := exec_advW hc hca hs hsa e p hp he' t' q' hx
        simp only [Option.bind_some] at h
        have hf := iterate_fits
          (fun q hq => afterSep_fits (exec_fits src toks hc hs sep q hq)
            (fun q' _ hq' => exec_fits src toks hc hs e q' hq')) (toks.length + 1) q' [t']
          (exec_fits src toks hc hs e p hp _ hx t' q' rfl).2 _ h t q rfl
        exact Nat.lt_of_lt_of_le hq' hf.1
      | error => simp at h
      | fail => simp at h
      | cutFail => simp at h
termination_by structural e

theorem execSeq_advW {adv : R → Bool} {call : Nat → R → Option (Res V)}
    (hc : ∀ q r, q ≤ toks.length → Fits toks.length q (call q r))
    (hca : ∀ q r, q ≤ toks.length → adv r = true → Adv q (call q r)) {seeds : Seeds R V}
    (hs : SeedFits toks.length seeds)
    (hsa : ∀ r q s, seedFor seeds r q = some s → Adv q (some s)) (items : List (Peg R)) (cut : Bool) (acc : List (PTree V))
    (p : Nat) (hp : p ≤ toks.length) (he : Peg.allStayW adv items = false) :
    Adv p (execSeq src toks call seeds items cut acc p) :=
  match items with
  | [] => by simp [Peg.allStayW] at he
  | e :: rest => by
    intro t q h
    simp only [execSeq] at h
    cases hx : exec src toks call seeds e p with
    | none => rw [hx] at h; cases h
    | some a =>
      rw [hx] at h
      cases a with
      | ok t' q' =>
        simp only [Option.bind_some] at h
        have hq' := exec_fits src toks hc hs e p hp _ hx t' q' rfl
        cases hm : e.mayStayW adv with
        | false =>
          have hlt := exec_advW hc hca hs hsa e p hp hm t' q' hx
          have hf := execSeq_fits src toks hc hs rest _ _ q' hq'.2 _ h t q rfl
          exact Nat.lt_of_lt_of_le hlt hf.1
        | true =>
          have hrest : Peg.allStayW adv rest = false := by
            simpa only [Peg.allStayW, hm, Bool.true_and] using he
          exact Nat.lt_of_le_of_lt hq'.1 (execSeq_advW hc hca hs hsa rest _ _ q' hq'.2 hrest t q h)
      | error => simp at h
      | fail => cases cut <;> simp at h
      | cutFail => cases cut <;> simp at h
termination_by structural items

theorem execChoice_advW {adv : R → Bool} {call : Nat → R → Option (Res V)}
    (hc : ∀ q r, q ≤ toks.length → Fits toks.length q (call q r))
    (hca : ∀ q r, q ≤ toks.length → adv r = true → Adv q (call q r)) {seeds : Seeds R V}
    (hs : SeedFits toks.length seeds)
    (hsa : ∀ r q s, seedFor seeds r q = some s → Adv q (some s)) (alts : List (Peg R)) (i : Nat) (p : Nat)
    (hp : p ≤ toks.length) (he : Peg.anyStayW adv alts = false) :
    Adv p (execChoice src toks call seeds alts i p) :=
  match alts with
  | [] => by intro t q h; simp [execChoice] at h
  | a :: rest => by
    have ha : a.mayStayW adv = false ∧ Peg.anyStayW adv rest = false := by
      simpa only [Peg.anyStayW, Bool.or_eq_false_iff] using he
    intro t q h
    simp only [execChoice] at h
    cases hx : exec src toks call seeds a p with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      cases x with
      | ok t' q' =>
        simp only [Option.bind_some, Option.some.injEq, Res.ok.injEq] at h
        rw [← h.2]
        exact exec_advW hc hca hs hsa a p hp ha.1 t' q' hx
      | error => simp at h
      | fail => exact execChoice_advW hc hca hs hsa rest _ p hp ha.2 t q h
      | cutFail => simp at h
termination_by structural alts

end

mutual

theorem exec_some {call : Nat → R → Option (Res V)}
    (hc : ∀ q r, q ≤ toks.length → Fits toks.length q (call q r)) {seeds : Seeds R V}
    (hs : SeedFits toks.length seeds) (e : Peg R) (p : Nat) (hp : p ≤ toks.length)
    (hr : Reach toks call seeds p e.leftCalls) : (exec src toks call seeds e p).isSome = true :=
  match e with
  | .tok _ => by simp only [exec, Option.isSome_some]
  | .soft _ => by simp only [exec, Option.isSome_some]
  | .forced _ => by simp only [exec, Option.isSome_some]
  | .cut => by simp only [exec, Option.isSome_some]
  | .ref r => by
    simp only [exec]
    cases hseed : seedFor seeds r p with
    | some s => rfl
    | none => exact hr p r (Nat.le_refl p) hp (fun _ => by simp [Peg.leftCalls]) hseed
  | .seq items => by
    simp only [exec]
    exact execSeq_some hc hs items false [] p hp
      (Reach.up toks (Nat.le_refl p) (fun _ r h => by simpa only [Peg.leftCalls] using h) hr)
  | .choice alts => by
    simp only [exec]
    exact execChoice_some hc hs alts 0 p hp
      (Reach.up toks (Nat.le_refl p) (fun _ r h => by simpa only [Peg.leftCalls] using h) hr)
  | .opt e => by
    simp only [exec, Option.isSome_map]
    exact exec_some hc hs e p hp
      (Reach.up toks (Nat.le_refl p) (fun _ r h => by simpa only [Peg.leftCalls] using h) hr)
  | .ahead e => by
    simp only [exec, Option.isSome_map]
    exact exec_some hc hs e p hp
      (Reach.up toks (Nat.le_refl p) (fun _ r h => by simpa only [Peg.leftCalls] using h) hr)
  | .notAhead e => by
    simp only [exec, Option.isSome_map]
    exact exec_some hc hs e p hp
      (Reach.up toks (Nat.le_refl p) (fun _ r h => by simpa only [Peg.leftCalls] using h) hr)
  | .star e => by
    simp only [exec]
    exact iterate_some (fun q hq => exec_fits src toks hc hs e q hq)
      (fun q hpq hq => exec_some hc hs e q hq
        (Reach.up toks hpq (fun _ r h => by simpa only [Peg.leftCalls] using h) hr))
      (toks.length + 1) p [] (Nat.le_refl p) hp (Nat.lt_succ_of_le (Nat.sub_le _ _))
  | .plus e => by
    simp only [exec, Option.isSome_map]
    exact iterate_some (fun q hq => exec_fits src toks hc hs e q hq)
      (fun q hpq hq => exec_some hc hs e q hq
        (Reach.up toks hpq (fun _ r h => by simpa only [Peg.leftCalls] using h) hr))
      (toks.length + 1) p [] (Nat.le_refl p) hp (Nat.lt_succ_of_le (Nat.sub_le _ _))
  | .gather sep e => by
    simp only [exec]
    apply isSome_bind (exec_some hc hs e p hp (Reach.up toks (Nat.le_refl p)
      (fun _ r h => by simp only [Peg.leftCalls]; exact List.mem_append_left _ h) hr))
    intro a ha
    cases a with
    | ok t q =>
      have hq := exec_fits src toks hc hs e p hp _ ha t q rfl
      have hsep : ∀ q', q ≤ q' → q' = p → ∀ r, r ∈ sep.leftCalls → r ∈ (Peg.gather sep e).leftCalls := by
        intro q' hqq' hq'p r hrm
        cases hm : e.mayStay with
        | false =>
          have hlt := exec_adv src toks hc hs e p hp hm t q ha
          have h2 := Nat.lt_of_lt_of_le hlt hqq'
          rw [hq'p] at h2
          exact absurd h2 (Nat.lt_irrefl p)
        | true =>
          simp only [Peg.leftCalls, hm, ↓reduceIte]
          exact List.mem_append_right _ hrm
      exact iterate_some
        (fun q' hq' => afterSep_fits (exec_fits src toks hc hs sep q' hq')
          (fun q'' _ hq'' => exec_fits src toks hc hs e q'' hq''))
        (fun q' hqq' hq' => afterSep_some
          (exec_some hc hs sep q' hq' (Reach.up toks (Nat.le_trans hq.1 hqq')
            (fun hq'p => hsep q' hqq' hq'p) hr))
          (fun t' q'' hsq => by
            have hq'' := exec_fits src toks hc hs sep q' hq' _ hsq t' q'' rfl
            exact exec_some hc hs e q'' hq''.2 (Reach.up toks
              (Nat.le_trans (Nat.le_trans hq.1 hqq') hq''.1)
              (fun _ r h => by simp only [Peg.leftCalls]; exact List.mem_append_left _ h) hr)))
        (toks.length + 1) q [t] (Nat.le_refl q) hq.2 (Nat.lt_succ_of_le (Nat.sub_le _ _))
    | error => rfl
    | fail => rfl
    | cutFail => rfl
termination_by structural e

theorem execSeq_some {call : Nat → R → Option (Res V)}
    (hc : ∀ q r, q ≤ toks.length → Fits toks.length q (call q r)) {seeds : Seeds R V}
    (hs : SeedFits toks.length seeds) (items : List (Peg R)) (cut : Bool) (acc : List (PTree V))
    (p : Nat) (hp : p ≤ toks.length) (hr : Reach toks call seeds p (Peg.leftCallsSeq items)) :
    (execSeq src toks call seeds items cut acc p).isSome = true :=
  match items with
  | [] => by simp only [execSeq, Option.isSome_some]
  | e :: rest => by
    simp only [execSeq]
    apply isSome_bind (exec_some hc hs e p hp (Reach.up toks (Nat.le_refl p)
      (fun _ r h => by simp only [Peg.leftCallsSeq]; exact List.mem_append_left _ h) hr))
    intro a ha
    cases a with
    | ok t q =>
      have hq := exec_fits src toks hc hs e p hp _ ha t q rfl
      apply execSeq_some hc hs rest _ _ q hq.2
      apply Reach.up toks hq.1 _ hr
      intro hqp r hrm
      cases hm : e.mayStay with
      | false =>
        have hlt := exec_adv src toks hc hs e p hp hm t q ha
        rw [hqp] at hlt
        exact absurd hlt (Nat.lt_irrefl p)
      | true =>
        simp only [Peg.leftCallsSeq, hm, ↓reduceIte]
        exact List.mem_append_right _ hrm
    | error => rfl
    | fail => cases cut <;> rfl
    | cutFail => cases cut <;> rfl
termination_by structural items

theorem execChoice_some {call : Nat → R → Option (Res V)}
    (hc : ∀ q r, q ≤ toks.length → Fits toks.length q (call q r)) {seeds : Seeds R V}
    (hs : SeedFits toks.length seeds) (alts : List (Peg R)) (i : Nat) (p : Nat)
    (hp : p ≤ toks.length) (hr : Reach toks call seeds p (Peg.leftCallsAlts alts)) :
    (execChoice src toks call seeds alts i p).isSome = true :=
  match alts with
  | [] => by simp only [execChoice, Option.isSome_some]
  | a :: rest => by
    simp only [execChoice]
    apply isSome_bind (exec_some hc hs a p hp (Reach.up toks (Nat.le_refl p)
      (fun _ r h => by simp only [Peg.leftCallsAlts]; exact List.mem_append_left _ h) hr))
    intro x _
    cases x with
    | ok t q => rfl
    | error => rfl
    | fail =>
      exact execChoice_some hc hs rest _ p hp (Reach.up toks (Nat.le_refl p)
        (fun _ r h => by simp only [Peg.leftCallsAlts]; exact List.mem_append_right _ h) hr)
    | cutFail => rfl
termination_by structural alts

end

theorem seedFor_filter_keep (l x : R) (p : Nat) :
    ∀ seeds : Seeds R V, seedFor (seeds.filter fun s => decide (s.1 = l)) x p =
      if l = x then seedFor seeds x p else none
  | [] => by simp only [List.filter_nil, seedFor, ite_self]
  | (r0, p0, s0) :: rest => by
    have ih := seedFor_filter_keep l x p rest
    by_cases h1 : r0 = l
    · subst h1
      simp only [List.filter_cons, decide_true, ↓reduceIte, seedFor, ih]
      by_cases h2 : r0 = x <;> simp [h2]
    · simp only [List.filter_cons, h1, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases h2 : l = x
      · subst h2
        simp [seedFor, h1]
      · simp [h2]

variable (g : Grammar R V)

theorem seedFor_keep (r x : R) (p : Nat) (seeds : Seeds R V) :
    (seedFor (g.keep r seeds) x p).isSome = (seeded g.leader seeds r p && decide (g.leader r = some x)) := by
  unfold Grammar.keep seeded
  cases hl : g.leader r with
  | none => simp [seedFor]
  | some l =>
    simp only [seedFor_filter_keep]
    by_cases h : l = x
    · subst h
      simp
    · simp [h]

theorem seedFor_grow {r : R} {p : Nat} {best : Res V} (seeds : Seeds R V) (hl : g.leftRec r = true)
    (x : R) : (seedFor ((r, p, best) :: g.keep r seeds) x p).isSome =
      seedAt g.leftRec g.leader r (seeded g.leader seeds r p) x := by
  unfold seedAt
  by_cases hx : r = x
  · subst hx
    simp [seedFor, hl]
  · have hx' : ¬ x = r := fun h => hx h.symm
    simp only [seedFor, hx, false_and, ↓reduceIte, seedFor_keep, hl, hx', decide_false,
      Bool.and_false, Bool.false_or]

theorem seedFor_once {r : R} {p : Nat} (seeds : Seeds R V) (hl : g.leftRec r = false) (x : R) :
    (seedFor (g.keep r seeds) x p).isSome =
      seedAt g.leftRec g.leader r (seeded g.leader seeds r p) x := by
  simp only [seedAt, seedFor_keep, hl, Bool.false_and, Bool.false_or]

theorem seeded_after {r : R} {p : Nat} {b : Bool} {seeds : Seeds R V}
    (hlink : ∀ x, (seedFor seeds x p).isSome = seedAt g.leftRec g.leader r b x) (x : R) :
    seeded g.leader seeds x p = modeAfter g.leftRec g.leader r b x := by
  unfold seeded modeAfter
  cases g.leader x with
  | none => rfl
  | some m => exact hlink m

theorem body_some {rank : R → Bool → Nat} {K m : Nat}
    (hstep : ∀ r b, RankStep g.body g.leftRec g.leader rank r b = true) (hK : ∀ r b, rank r b < K)
    (ih : ∀ seeds p r, SeedFits toks.length seeds → p ≤ toks.length →
      (toks.length - p) * K + rank r (seeded g.leader seeds r p) < m →
        (run g src toks m seeds p r).isSome = true)
    {r : R} {p : Nat} {b : Bool} {seeds : Seeds R V} (hs : SeedFits toks.length seeds)
    (hp : p ≤ toks.length)
    (hlink : ∀ x, (seedFor seeds x p).isSome = seedAt g.leftRec g.leader r b x)
    (hm : (toks.length - p) * K + rank r b ≤ m) :
    (exec src toks (run g src toks m seeds) seeds (g.body r) p).isSome = true := by
  apply exec_some src toks (fun q x hq => run_fits src toks g m seeds q x hs hq) hs _ p hp
  intro q x hpq hq hleft hseed
  apply ih seeds q x hs hq
  rcases Nat.lt_or_eq_of_le hpq with hlt | heq
  · have h1 : toks.length - q < toks.length - p :=
      Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt hq) hlt
    have h2 : (toks.length - q) * K + rank x (seeded g.leader seeds x q) <
        (toks.length - q + 1) * K := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left (hK _ _) _
    exact Nat.lt_of_lt_of_le h2
      (Nat.le_trans (Nat.mul_le_mul_right K h1) (Nat.le_trans (Nat.le_add_right _ _) hm))
  · subst heq
    have hall := List.all_eq_true.mp (hstep r b) x (hleft rfl)
    have hnot : seedAt g.leftRec g.leader r b x = false := by
      rw [← hlink x, hseed]
      rfl
    rw [hnot, Bool.false_or] at hall
    rw [seeded_after g hlink x]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (of_decide_eq_true hall) _) hm

theorem run_some {rank : R → Bool → Nat} {K : Nat}
    (hstep : ∀ r b, RankStep g.body g.leftRec g.leader rank r b = true) (hK : ∀ r b, rank r b < K) :
    ∀ m seeds p r, SeedFits toks.length seeds → p ≤ toks.length →
      (toks.length - p) * K + rank r (seeded g.leader seeds r p) < m →
        (run g src toks m seeds p r).isSome = true := by
  intro m
  induction m with
  | zero => intro seeds p r _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro seeds p r hs hp h
    have hm := Nat.le_of_lt_succ h
    rw [run_succ src toks g]
    split
    · next hl =>
      apply growLoop_some
        (fun best hb => Fits.map (exec_fits src toks
          (fun q x hq => run_fits src toks g m _ q x (SeedFits.cons hb (hs.keep g r)) hq)
          (SeedFits.cons hb (hs.keep g r)) _ p hp) (ruleRes_fits g src toks r))
        _ _ .fail p ResFits.fail hp (Nat.lt_succ_of_le (Nat.sub_le _ _))
      intro best hb
      rw [Option.isSome_map]
      exact body_some src toks g hstep hK ih (SeedFits.cons hb (hs.keep g r)) hp
        (seedFor_grow g seeds hl) hm
    · next hl =>
      rw [Option.isSome_map]
      exact body_some src toks g hstep hK ih (hs.keep g r) hp
        (seedFor_once g seeds (Bool.of_not_eq_true hl)) hm

theorem growLoop_adv {p : Nat} {round : Res V → Option (Res V)} :
    ∀ k best e, p ≤ e → (∀ t q, best = .ok t q → p < q) → Adv p (growLoop round k best e) := by
  intro k
  induction k with
  | zero => intro best e _ _ t q h; simp [growLoop] at h
  | succ k ih =>
    intro best e hpe hb t q h
    simp only [growLoop] at h
    cases hx : round best with
    | none => rw [hx] at h; cases h
    | some a =>
      rw [hx] at h
      cases a with
      | ok t' q' =>
        by_cases hlt : e < q'
        · simp only [Option.bind_some, hlt, ↓reduceIte] at h
          exact ih _ q' (Nat.le_of_lt (Nat.lt_of_le_of_lt hpe hlt))
            (fun t2 q2 h2 => by cases h2; exact Nat.lt_of_le_of_lt hpe hlt) t q h
        · simp only [Option.bind_some, hlt, ↓reduceIte, Option.some.injEq] at h
          exact hb t q h
      | error => simp at h
      | fail =>
        simp only [Option.bind_some, Option.some.injEq] at h
        exact hb t q h
      | cutFail =>
        simp only [Option.bind_some, Option.some.injEq] at h
        exact hb t q h

omit [DecidableEq R] in
theorem Adv.map_ruleRes {p : Nat} {o : Option (Res V)} (g : Grammar R V) (r : R) (p0 : Nat)
    (h : Adv p o) : Adv p (o.map (ruleRes g src toks r p0)) := by
  intro t q hq
  cases o with
  | none => simp at hq
  | some a =>
    cases a with
    | ok t' q' =>
      simp only [Option.map_some, ruleRes, Option.some.injEq, Res.ok.injEq] at hq
      rw [← hq.2]
      exact h t' q' rfl
    | error => simp [ruleRes] at hq
    | fail => simp [ruleRes] at hq
    | cutFail => simp [ruleRes] at hq

theorem run_adv {adv : R → Bool} (hg : ∀ r, adv r = true → (g.body r).mayStayW adv = false) :
    ∀ n p r, p ≤ toks.length → adv r = true → Adv p (run g src toks n [] p r) := by
  intro n
  induction n with
  | zero => intro p r _ _ t q h; simp [run] at h
  | succ n ih =>
    intro p r hp ha
    rw [run_succ src toks g]
    split
    · exact growLoop_adv _ _ _ (Nat.le_refl p) (fun t q h => nomatch h)
    · simp only [keep_nil]
      apply Adv.map_ruleRes (src := src) (toks := toks)
      exact exec_advW src toks (fun q x hq => run_fits src toks g n [] q x (fun _ hx => by cases hx) hq)
        (fun q x hq hx => ih q x hq hx) (fun _ hx => by cases hx)
        (fun r' q s h => by simp [seedFor] at h) (g.body r) p hp (hg r ha)

end

theorem Rule.mem_all (r : Rule) : r ∈ Rule.all := by
  cases r <;> decide

theorem rule_ranks : Rule.all.all (fun r =>
    RankStep Rule.body Rule.leftRecursive Rule.leader Rule.rank r false &&
    RankStep Rule.body Rule.leftRecursive Rule.leader Rule.rank r true &&
    decide (Rule.rank r false < Rule.count) && decide (Rule.rank r true < Rule.count)) = true := by
  decide +kernel

theorem pythonGrammar_body : pythonGrammar.body = Rule.body := by
  funext r
  exact spine_body r

theorem pythonGrammar_leftRec : pythonGrammar.leftRec = Rule.leftRecursive := by
  funext r
  show (if r.isStub then Rule.leftRecursive r else r.leftRecursive) = r.leftRecursive
  split <;> rfl

theorem pythonGrammar_leader : pythonGrammar.leader = Rule.leader := by
  funext r
  show (if r.isStub then Rule.leader r else r.leader) = r.leader
  split <;> rfl

theorem rule_rank_step (r : Rule) (b : Bool) :
    RankStep pythonGrammar.body pythonGrammar.leftRec pythonGrammar.leader Rule.rank r b = true := by
  rw [pythonGrammar_body, pythonGrammar_leftRec, pythonGrammar_leader]
  have h := List.all_eq_true.mp rule_ranks r (Rule.mem_all r)
  simp only [Bool.and_eq_true] at h
  cases b
  · exact h.1.1.1
  · exact h.1.1.2

theorem rule_rank_lt (r : Rule) (b : Bool) : Rule.rank r b < Rule.count := by
  have h := List.all_eq_true.mp rule_ranks r (Rule.mem_all r)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  cases b
  · exact h.1.2
  · exact h.2

theorem grammar_body_advancing (st : Stubs) (r : Rule) (h : Rule.advances r = true) :
    ((grammar st).body r).mayStayW Rule.advances = false := by
  show (spine st.body r).mayStayW Rule.advances = false
  unfold spine
  cases hw : r.written with
  | some body =>
    have hb : spine Rule.body r = r.body := spine_body r
    unfold spine at hb
    rw [hw] at hb
    exact hb ▸ Rule.advances_body r h
  | none => exact st.advancing r (by simp [Rule.isStub, hw]) h

theorem parseRule_adv (st : Stubs) (src : List Nat) (toks : List Tok) (r : Rule) (p n q : Nat)
    (v : Value) (hp : p ≤ toks.length) (hadv : Rule.advances r = true)
    (h : parseRule (grammar st) src toks n r p = some (.matched v q)) : p < q := by
  unfold parseRule at h
  have hrun := run_adv src toks (grammar st) (grammar_body_advancing st) n p r hp hadv
  cases hx : run (grammar st) src toks n [] p r with
  | none => simp [hx] at h
  | some res =>
    rw [hx] at h
    cases res with
    | ok t q' =>
      have hlt := hrun t q' hx
      cases t <;> simp [Res.outcome] at h
      obtain ⟨-, hq⟩ := h
      rw [← hq]
      exact hlt
    | error => simp [Res.outcome] at h
    | fail => simp [Res.outcome] at h
    | cutFail => simp [Res.outcome] at h

theorem grammar_fuel_enough (src : List Nat) (toks : List Tok) (r : Rule) (p fuel : Nat)
    (hp : p ≤ toks.length) (hfuel : fuelBound toks.length ≤ fuel) :
    (run pythonGrammar src toks fuel [] p r).isSome = true := by
  apply run_some src toks pythonGrammar rule_rank_step rule_rank_lt fuel [] p r
    (fun _ hx => by cases hx) hp
  have h1 : (toks.length - p) * Rule.count + Rule.rank r (seeded pythonGrammar.leader ([] : Seeds Rule Value) r p) <
      (toks.length - p + 1) * Rule.count := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left (rule_rank_lt _ _) _
  have h2 : (toks.length - p + 1) * Rule.count ≤ fuelBound toks.length :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.sub_le _ _))
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 hfuel)

theorem grammar_fuel_stable (src : List Nat) (toks : List Tok) (r : Rule) (p fuel : Nat)
    (hp : p ≤ toks.length) (hfuel : fuelBound toks.length ≤ fuel) :
    run pythonGrammar src toks fuel [] p r =
      run pythonGrammar src toks (fuelBound toks.length) [] p r := by
  obtain ⟨res, h⟩ := Option.isSome_iff_exists.mp
    (grammar_fuel_enough src toks r p _ hp (Nat.le_refl _))
  rw [h, run_mono src toks pythonGrammar hfuel h]

theorem parseRule_fuel_stable (src : List Nat) (toks : List Tok) (r : Rule) (p fuel : Nat)
    (hp : p ≤ toks.length) (hfuel : fuelBound toks.length ≤ fuel) :
    (parseRule pythonGrammar src toks fuel r p).isSome = true ∧
      parseRule pythonGrammar src toks fuel r p =
        parseRule pythonGrammar src toks (fuelBound toks.length) r p := by
  unfold parseRule
  rw [Option.isSome_map, grammar_fuel_stable src toks r p fuel hp hfuel]
  exact ⟨grammar_fuel_enough src toks r p _ hp (Nat.le_refl _), rfl⟩

end Spec
