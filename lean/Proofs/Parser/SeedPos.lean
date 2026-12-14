import Spec.PegLemmas

namespace Spec

section

variable {R V : Type} [DecidableEq R]

def SeedAgree (q : Nat) (seeds seeds' : Seeds R V) : Prop :=
  ∀ r p, q ≤ p → seedFor seeds r p = seedFor seeds' r p

theorem SeedAgree.mono {q q' : Nat} {seeds seeds' : Seeds R V} (h : SeedAgree q seeds seeds')
    (hq : q ≤ q') : SeedAgree q' seeds seeds' :=
  fun r p hp => h r p (Nat.le_trans hq hp)

theorem SeedAgree.cons {q : Nat} {seeds seeds' : Seeds R V} (h : SeedAgree q seeds seeds')
    (x : R × Nat × Res V) : SeedAgree q (x :: seeds) (x :: seeds') := by
  intro r p hp
  obtain ⟨r0, p0, s⟩ := x
  simp only [seedFor]
  rw [h r p hp]

theorem seedFor_filter (l : R) (seeds : Seeds R V) (r : R) (p : Nat) :
    seedFor (seeds.filter fun s => decide (s.1 = l)) r p = if r = l then seedFor seeds r p else none := by
  induction seeds with
  | nil => simp [seedFor]
  | cons x rest ih =>
    obtain ⟨r0, p0, s⟩ := x
    by_cases h0 : r0 = l
    · subst h0
      simp only [List.filter_cons, decide_true, ↓reduceIte, seedFor, ih]
      by_cases hr : r = r0
      · subst hr
        simp
      · have hr' : ¬ r0 = r := fun h => hr h.symm
        simp [hr, hr']
    · simp only [List.filter_cons, h0, decide_false, Bool.false_eq_true, ↓reduceIte, ih, seedFor]
      by_cases hr : r = l
      · subst hr
        simp [h0]
      · simp [hr]

theorem SeedAgree.keep (g : Grammar R V) (r : R) {q : Nat} {seeds seeds' : Seeds R V}
    (h : SeedAgree q seeds seeds') : SeedAgree q (g.keep r seeds) (g.keep r seeds') := by
  intro r' p hp
  unfold Grammar.keep
  cases g.leader r with
  | none => simp [seedFor]
  | some l => simp only [seedFor_filter, h r' p hp]

variable (src : List Nat) (toks : List Tok)

theorem iterate_congr {step step' : Nat → Option (Res V)} (p0 : Nat)
    (hst : ∀ q, p0 ≤ q → q ≤ toks.length → step q = step' q)
    (hF : ∀ q, q ≤ toks.length → Fits toks.length q (step q)) :
    ∀ k p acc, p0 ≤ p → p ≤ toks.length → iterate step k p acc = iterate step' k p acc := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro p acc h0 hp
    simp only [iterate]
    rw [← hst p h0 hp]
    cases hx : step p with
    | none => rfl
    | some res =>
      cases res with
      | ok t q =>
        have hq := hF p hp _ hx t q rfl
        simp only [Option.bind_some]
        by_cases hpq : p < q
        · simp only [hpq, ↓reduceIte]
          exact ih q (acc ++ [t]) (Nat.le_trans h0 hq.1) hq.2
        · simp only [hpq, ↓reduceIte]
      | error => rfl
      | fail => rfl
      | cutFail => rfl

theorem growLoop_congr {round round' : Res V → Option (Res V)} {p : Nat}
    (hr : ∀ b, ResFits toks.length p b → round b = round' b)
    (hF : ∀ b, ResFits toks.length p b → Fits toks.length p (round b)) :
    ∀ k best e, ResFits toks.length p best → growLoop round k best e = growLoop round' k best e := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro best e hb
    simp only [growLoop]
    rw [← hr best hb]
    cases hx : round best with
    | none => rfl
    | some res =>
      cases res with
      | ok t q =>
        have ha := hF best hb _ hx
        simp only [Option.bind_some]
        by_cases hq : e < q
        · simp only [hq, ↓reduceIte]
          exact ih (.ok t q) q ha
        · simp only [hq, ↓reduceIte]
      | error => rfl
      | fail => rfl
      | cutFail => rfl

mutual

theorem exec_congr {call call' : Nat → R → Option (Res V)} {seeds seeds' : Seeds R V} (p0 : Nat)
    (hc : ∀ q r, p0 ≤ q → q ≤ toks.length → call q r = call' q r)
    (hcF : ∀ q r, q ≤ toks.length → Fits toks.length q (call q r))
    (hs : SeedFits toks.length seeds) (hss : SeedAgree p0 seeds seeds') (e : Peg R) (p : Nat)
    (h0 : p0 ≤ p) (hp : p ≤ toks.length) :
    exec src toks call seeds e p = exec src toks call' seeds' e p :=
  match e with
  | .tok _ => by simp only [exec]
  | .soft _ => by simp only [exec]
  | .forced _ => by simp only [exec]
  | .cut => by simp only [exec]
  | .ref r => by
    simp only [exec]
    rw [← hss r p h0]
    cases hsf : seedFor seeds r p with
    | some s => rfl
    | none => exact hc p r h0 hp
  | .seq items => by
    simp only [exec]
    exact execSeq_congr p0 hc hcF hs hss items false [] p h0 hp
  | .choice alts => by
    simp only [exec]
    exact execChoice_congr p0 hc hcF hs hss alts 0 p h0 hp
  | .opt e => by
    simp only [exec]
    rw [exec_congr p0 hc hcF hs hss e p h0 hp]
  | .star e => by
    simp only [exec]
    exact iterate_congr toks p0 (fun q h1 h2 => exec_congr p0 hc hcF hs hss e q h1 h2)
      (fun q hq => exec_fits src toks hcF hs e q hq) _ p [] h0 hp
  | .plus e => by
    simp only [exec]
    rw [iterate_congr toks p0 (fun q h1 h2 => exec_congr p0 hc hcF hs hss e q h1 h2)
      (fun q hq => exec_fits src toks hcF hs e q hq) _ p [] h0 hp]
  | .gather sep e => by
    simp only [exec]
    have h1 := exec_congr p0 hc hcF hs hss e p h0 hp
    have hf := exec_fits src toks hcF hs e p hp
    rw [← h1]
    cases hx : exec src toks call seeds e p with
    | none => rfl
    | some res =>
      cases res with
      | ok t q =>
        have hq := hf _ hx t q rfl
        simp only [Option.bind_some]
        refine iterate_congr toks p0 (fun q h1 h2 => ?_)
          (fun q hq => afterSep_fits (exec_fits src toks hcF hs sep q hq)
            (fun q' _ hq' => exec_fits src toks hcF hs e q' hq')) _ q [t] (Nat.le_trans h0 hq.1) hq.2
        have h2' := exec_congr p0 hc hcF hs hss sep q h1 h2
        have hf2 := exec_fits src toks hcF hs sep q h2
        rw [← h2']
        simp only [afterSep]
        cases hy : exec src toks call seeds sep q with
        | none => rfl
        | some res2 =>
          cases res2 with
          | ok t' q' =>
            have hq2 := hf2 _ hy t' q' rfl
            simp only [Option.bind_some]
            exact exec_congr p0 hc hcF hs hss e q' (Nat.le_trans h1 hq2.1) hq2.2
          | error => rfl
          | fail => rfl
          | cutFail => rfl
      | error => rfl
      | fail => rfl
      | cutFail => rfl
  | .ahead e => by
    simp only [exec]
    rw [exec_congr p0 hc hcF hs hss e p h0 hp]
  | .notAhead e => by
    simp only [exec]
    rw [exec_congr p0 hc hcF hs hss e p h0 hp]
termination_by structural e

theorem execSeq_congr {call call' : Nat → R → Option (Res V)} {seeds seeds' : Seeds R V} (p0 : Nat)
    (hc : ∀ q r, p0 ≤ q → q ≤ toks.length → call q r = call' q r)
    (hcF : ∀ q r, q ≤ toks.length → Fits toks.length q (call q r))
    (hs : SeedFits toks.length seeds) (hss : SeedAgree p0 seeds seeds') (items : List (Peg R))
    (cut : Bool) (acc : List (PTree V)) (p : Nat) (h0 : p0 ≤ p) (hp : p ≤ toks.length) :
    execSeq src toks call seeds items cut acc p = execSeq src toks call' seeds' items cut acc p :=
  match items with
  | [] => by simp only [execSeq]
  | e :: rest => by
    have h1 := exec_congr p0 hc hcF hs hss e p h0 hp
    have hf := exec_fits src toks hcF hs e p hp
    simp only [execSeq]
    rw [← h1]
    cases hx : exec src toks call seeds e p with
    | none => rfl
    | some res =>
      cases res with
      | ok t q =>
        have hq := hf _ hx t q rfl
        simp only [Option.bind_some]
        exact execSeq_congr p0 hc hcF hs hss rest _ _ q (Nat.le_trans h0 hq.1) hq.2
      | error => rfl
      | fail => rfl
      | cutFail => rfl
termination_by structural items

theorem execChoice_congr {call call' : Nat → R → Option (Res V)} {seeds seeds' : Seeds R V}
    (p0 : Nat) (hc : ∀ q r, p0 ≤ q → q ≤ toks.length → call q r = call' q r)
    (hcF : ∀ q r, q ≤ toks.length → Fits toks.length q (call q r))
    (hs : SeedFits toks.length seeds) (hss : SeedAgree p0 seeds seeds') (alts : List (Peg R))
    (i : Nat) (p : Nat) (h0 : p0 ≤ p) (hp : p ≤ toks.length) :
    execChoice src toks call seeds alts i p = execChoice src toks call' seeds' alts i p :=
  match alts with
  | [] => by simp only [execChoice]
  | a :: rest => by
    have h1 := exec_congr p0 hc hcF hs hss a p h0 hp
    simp only [execChoice]
    rw [← h1]
    cases hx : exec src toks call seeds a p with
    | none => rfl
    | some res =>
      cases res with
      | ok t q => rfl
      | error => rfl
      | fail =>
        simp only [Option.bind_some]
        exact execChoice_congr p0 hc hcF hs hss rest _ p h0 hp
      | cutFail => rfl
termination_by structural alts

end

variable (g : Grammar R V)

theorem run_congr : ∀ n seeds seeds' q r, SeedFits toks.length seeds → SeedAgree q seeds seeds' →
    q ≤ toks.length → run g src toks n seeds q r = run g src toks n seeds' q r := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro seeds seeds' q r hs hss hq
    rw [run_succ src toks g, run_succ src toks g]
    have hk := hss.keep g r
    have hks := hs.keep g r
    by_cases hl : g.leftRec r = true
    · simp only [hl, ↓reduceIte]
      refine growLoop_congr toks (p := q) (fun b hb => ?_) (fun b hb => ?_) _ .fail _ ResFits.fail
      · have hsb := SeedFits.cons (r := r) hb hks
        have hb' := (hk.cons (r, q, b))
        rw [exec_congr src toks q
          (fun q' r' h1 h2 => ih _ _ q' r' hsb (hb'.mono h1) h2)
          (fun q' r' h2 => run_fits src toks g n _ q' r' hsb h2) hsb hb' _ q (Nat.le_refl _) hq]
      · have hsb := SeedFits.cons (r := r) hb hks
        exact Fits.map (exec_fits src toks (fun q' r' h2 => run_fits src toks g n _ q' r' hsb h2) hsb _ q hq)
          (ruleRes_fits g src toks r)
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]
      rw [exec_congr src toks q
        (fun q' r' h1 h2 => ih _ _ q' r' hks (hk.mono h1) h2)
        (fun q' r' h2 => run_fits src toks g n _ q' r' hks h2) hks hk _ q (Nat.le_refl _) hq]

theorem run_far (n : Nat) (r0 : R) (p q : Nat) (b : Res V) (hb : ResFits toks.length p b)
    (hpq : p < q) (hq : q ≤ toks.length) (r : R) :
    run g src toks n [(r0, p, b)] q r = run g src toks n [] q r := by
  refine run_congr src toks g n _ _ q r ?_ ?_ hq
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact hb
  · intro r' p' hp'
    have : ¬ (r0 = r' ∧ p = p') := fun h => Nat.lt_irrefl p (by
      have h2 := h.2
      subst h2
      exact Nat.lt_of_lt_of_le hpq hp')
    simp [seedFor, this]

theorem execSeq_far (n : Nat) (r0 : R) (p q : Nat) (b : Res V) (hb : ResFits toks.length p b)
    (hpq : p < q) (hq : q ≤ toks.length) (items : List (Peg R)) (cut : Bool) (acc : List (PTree V)) :
    execSeq src toks (run g src toks n [(r0, p, b)]) [(r0, p, b)] items cut acc q =
      execSeq src toks (run g src toks n []) [] items cut acc q := by
  have hs : SeedFits toks.length [(r0, p, b)] := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact hb
  refine execSeq_congr src toks q ?_ ?_ hs ?_ items cut acc q (Nat.le_refl _) hq
  · intro q' r' h1 h2
    exact run_far src toks g n r0 p q' b hb (Nat.lt_of_lt_of_le hpq h1) h2 r'
  · intro q' r' h2
    exact run_fits src toks g n _ q' r' hs h2
  · intro r' p' hp'
    have : ¬ (r0 = r' ∧ p = p') := fun h => Nat.lt_irrefl p (by
      have h2 := h.2
      subst h2
      exact Nat.lt_of_lt_of_le hpq hp')
    simp [seedFor, this]

end

end Spec
