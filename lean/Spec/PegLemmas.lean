import Spec.Peg

namespace Spec

def Le {α : Type} (x y : Option α) : Prop := ∀ a, x = some a → y = some a

theorem Le.refl {α : Type} (x : Option α) : Le x x := fun _ h => h

theorem Le.none {α : Type} (y : Option α) : Le none y := fun _ h => nomatch h

theorem Le.bind {α β : Type} {x y : Option α} {k k' : α → Option β} (hx : Le x y)
    (hk : ∀ a, Le (k a) (k' a)) : Le (x.bind k) (y.bind k') := by
  intro b h
  cases hxa : x with
  | none => rw [hxa] at h; cases h
  | some a => rw [hxa] at h; rw [hx a hxa]; exact hk a b h

theorem Le.map {α β : Type} {x y : Option α} (f : α → β) (hx : Le x y) :
    Le (x.map f) (y.map f) := by
  intro b h
  cases hxa : x with
  | none => rw [hxa] at h; cases h
  | some a => rw [hxa] at h; rw [hx a hxa]; exact h

theorem Le.ite {α : Type} {c : Prop} [Decidable c] {x y x' y' : Option α} (h1 : Le x x')
    (h2 : Le y y') : Le (if c then x else y) (if c then x' else y') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1
  · simp only [hc, ↓reduceIte]; exact h2

theorem iterate_le {V : Type} {step step' : Nat → Option (Res V)}
    (hs : ∀ q, Le (step q) (step' q)) :
    ∀ k k', k ≤ k' → ∀ p acc, Le (iterate step k p acc) (iterate step' k' p acc) := by
  intro k
  induction k with
  | zero => intro k' _ p acc; exact Le.none _
  | succ k ih =>
    intro k' hk p acc
    cases k' with
    | zero => exact absurd hk (Nat.not_succ_le_zero k)
    | succ k' =>
      simp only [iterate]
      apply Le.bind (hs p)
      intro a
      cases a with
      | ok t q => exact Le.ite (ih k' (Nat.le_of_succ_le_succ hk) q _) (Le.refl _)
      | error => exact Le.refl _
      | fail => exact Le.refl _
      | cutFail => exact Le.refl _

theorem growLoop_le {V : Type} {round round' : Res V → Option (Res V)}
    (hr : ∀ b, Le (round b) (round' b)) :
    ∀ k k', k ≤ k' → ∀ best e, Le (growLoop round k best e) (growLoop round' k' best e) := by
  intro k
  induction k with
  | zero => intro k' _ best e; exact Le.none _
  | succ k ih =>
    intro k' hk best e
    cases k' with
    | zero => exact absurd hk (Nat.not_succ_le_zero k)
    | succ k' =>
      simp only [growLoop]
      apply Le.bind (hr best)
      intro a
      cases a with
      | ok t q => exact Le.ite (ih k' (Nat.le_of_succ_le_succ hk) _ q) (Le.refl _)
      | error => exact Le.refl _
      | fail => exact Le.refl _
      | cutFail => exact Le.refl _

theorem afterSep_le {V : Type} {s s' : Option (Res V)} {k k' : Nat → Option (Res V)}
    (hs : Le s s') (hk : ∀ q, Le (k q) (k' q)) : Le (afterSep s k) (afterSep s' k') := by
  simp only [afterSep]
  apply Le.bind hs
  intro a
  cases a with
  | ok t q => exact hk q
  | error => exact Le.refl _
  | fail => exact Le.refl _
  | cutFail => exact Le.refl _

section

variable {R V : Type} [DecidableEq R] (src : List Nat) (toks : List Tok)

mutual

theorem exec_le {call call' : Nat → R → Option (Res V)} (hc : ∀ q r, Le (call q r) (call' q r))
    (seeds : Seeds R V) (e : Peg R) (p : Nat) :
    Le (exec src toks call seeds e p) (exec src toks call' seeds e p) :=
  match e with
  | .tok _ => by simp only [exec]; exact Le.refl _
  | .soft _ => by simp only [exec]; exact Le.refl _
  | .forced _ => by simp only [exec]; exact Le.refl _
  | .cut => by simp only [exec]; exact Le.refl _
  | .ref r => by
    simp only [exec]
    cases seedFor seeds r p with
    | some s => exact Le.refl _
    | none => exact hc p r
  | .seq items => by simp only [exec]; exact execSeq_le hc seeds items false [] p
  | .choice alts => by simp only [exec]; exact execChoice_le hc seeds alts 0 p
  | .opt e => by simp only [exec]; exact Le.map _ (exec_le hc seeds e p)
  | .star e => by
    simp only [exec]
    exact iterate_le (fun q => exec_le hc seeds e q) _ _ (Nat.le_refl _) p []
  | .plus e => by
    simp only [exec]
    exact Le.map _ (iterate_le (fun q => exec_le hc seeds e q) _ _ (Nat.le_refl _) p [])
  | .gather sep e => by
    simp only [exec]
    apply Le.bind (exec_le hc seeds e p)
    intro a
    cases a with
    | ok t q =>
      exact iterate_le
        (fun q => afterSep_le (exec_le hc seeds sep q) (fun q' => exec_le hc seeds e q'))
        _ _ (Nat.le_refl _) q [t]
    | error => exact Le.refl _
    | fail => exact Le.refl _
    | cutFail => exact Le.refl _
  | .ahead e => by simp only [exec]; exact Le.map _ (exec_le hc seeds e p)
  | .notAhead e => by simp only [exec]; exact Le.map _ (exec_le hc seeds e p)
termination_by structural e

theorem execSeq_le {call call' : Nat → R → Option (Res V)}
    (hc : ∀ q r, Le (call q r) (call' q r))
    (seeds : Seeds R V) (items : List (Peg R)) (cut : Bool) (acc : List (PTree V)) (p : Nat) :
    Le (execSeq src toks call seeds items cut acc p)
      (execSeq src toks call' seeds items cut acc p) :=
  match items with
  | [] => by simp only [execSeq]; exact Le.refl _
  | e :: rest => by
    simp only [execSeq]
    apply Le.bind (exec_le hc seeds e p)
    intro a
    cases a with
    | ok t q => exact execSeq_le hc seeds rest _ _ q
    | error => exact Le.refl _
    | fail => exact Le.refl _
    | cutFail => exact Le.refl _
termination_by structural items

theorem execChoice_le {call call' : Nat → R → Option (Res V)}
    (hc : ∀ q r, Le (call q r) (call' q r))
    (seeds : Seeds R V) (alts : List (Peg R)) (i : Nat) (p : Nat) :
    Le (execChoice src toks call seeds alts i p)
      (execChoice src toks call' seeds alts i p) :=
  match alts with
  | [] => by simp only [execChoice]; exact Le.refl _
  | a :: rest => by
    simp only [execChoice]
    apply Le.bind (exec_le hc seeds a p)
    intro x
    cases x with
    | ok t q => exact Le.refl _
    | error => exact Le.refl _
    | fail => exact execChoice_le hc seeds rest _ p
    | cutFail => exact Le.refl _
termination_by structural alts

end

variable (g : Grammar R V)

theorem run_succ (n : Nat) (seeds : Seeds R V) (p : Nat) (r : R) :
    run g src toks (n + 1) seeds p r =
      if g.leftRec r then
        growLoop (fun best => (exec src toks (run g src toks n ((r, p, best) :: g.keep r seeds))
          ((r, p, best) :: g.keep r seeds) (g.body r) p).map (ruleRes g src toks r p))
          (toks.length + 1) .fail p
      else (exec src toks (run g src toks n (g.keep r seeds)) (g.keep r seeds) (g.body r) p).map
        (ruleRes g src toks r p) := by
  unfold run Grammar.keep
  cases g.leader r <;> rfl

theorem run_le : ∀ n m, n ≤ m → ∀ seeds p r,
    Le (run g src toks n seeds p r) (run g src toks m seeds p r) := by
  intro n
  induction n with
  | zero => intro m _ seeds p r; exact Le.none _
  | succ n ih =>
    intro m hm seeds p r
    cases m with
    | zero => exact absurd hm (Nat.not_succ_le_zero n)
    | succ m =>
      have hnm : n ≤ m := Nat.le_of_succ_le_succ hm
      rw [run_succ, run_succ]
      apply Le.ite
      · exact growLoop_le (fun best => Le.map _ (exec_le src toks (ih m hnm _) _ _ p)) _ _
          (Nat.le_refl _) _ _
      · exact Le.map _ (exec_le src toks (ih m hnm _) _ _ p)

theorem run_mono {n m : Nat} (hnm : n ≤ m) {seeds : Seeds R V} {p : Nat} {r : R} {res : Res V}
    (h : run g src toks n seeds p r = some res) : run g src toks m seeds p r = some res :=
  run_le src toks g n m hnm seeds p r res h

theorem parseRule_mono {n m : Nat} (hnm : n ≤ m) {r : R} {p : Nat} {o : Outcome V}
    (h : parseRule g src toks n r p = some o) : parseRule g src toks m r p = some o :=
  Le.map Res.outcome (run_le src toks g n m hnm [] p r) o h

@[simp] theorem keep_nil (r : R) : g.keep r ([] : Seeds R V) = [] := by
  unfold Grammar.keep
  cases g.leader r <;> rfl

theorem keep_keep (r : R) (seeds : Seeds R V) : g.keep r (g.keep r seeds) = g.keep r seeds := by
  unfold Grammar.keep
  cases g.leader r with
  | none => rfl
  | some l => simp only [List.filter_filter, Bool.and_self]

theorem run_keep (n : Nat) (seeds : Seeds R V) (p : Nat) (r : R) :
    run g src toks n (g.keep r seeds) p r = run g src toks n seeds p r := by
  cases n with
  | zero => rfl
  | succ n => simp only [run_succ, keep_keep]

theorem run_drop {n : Nat} {seeds : Seeds R V} {r : R} (h : g.keep r seeds = []) (p : Nat) :
    run g src toks n seeds p r = run g src toks n [] p r := by
  rw [← run_keep src toks g n seeds p r, h]

theorem keep_none {r : R} (h : g.leader r = none) (seeds : Seeds R V) : g.keep r seeds = [] := by
  simp only [Grammar.keep, h]

end

def ResFits {V : Type} (len p : Nat) (r : Res V) : Prop := ∀ t q, r = .ok t q → p ≤ q ∧ q ≤ len

def Fits {V : Type} (len p : Nat) (o : Option (Res V)) : Prop := ∀ r, o = some r → ResFits len p r

theorem Fits.none {V : Type} {len p : Nat} : Fits (V := V) len p none := fun _ h => nomatch h

theorem Fits.some {V : Type} {len p : Nat} {r : Res V} (h : ResFits len p r) :
    Fits len p (some r) := by
  intro r' hr
  cases hr
  exact h

theorem Fits.map {V : Type} {len p : Nat} {o : Option (Res V)} {f : Res V → Res V}
    (ho : Fits len p o) (hf : ∀ r, ResFits len p r → ResFits len p (f r)) :
    Fits len p (o.map f) := by
  intro r' hr
  cases o with
  | none => cases hr
  | some r =>
    cases hr
    exact hf r (ho r rfl)

theorem Fits.bind {V : Type} {len p : Nat} {o : Option (Res V)} {k : Res V → Option (Res V)}
    (ho : Fits len p o) (hk : ∀ r, ResFits len p r → Fits len p (k r)) :
    Fits len p (o.bind k) := by
  intro r' hr
  cases o with
  | none => cases hr
  | some r => exact hk r (ho r rfl) r' hr

theorem ResFits.fail {V : Type} {len p : Nat} : ResFits (V := V) len p .fail :=
  fun _ _ h => nomatch h

theorem ResFits.cutFail {V : Type} {len p : Nat} : ResFits (V := V) len p .cutFail :=
  fun _ _ h => nomatch h

theorem ResFits.error {V : Type} {len p : Nat} : ResFits (V := V) len p .error :=
  fun _ _ h => nomatch h

theorem ResFits.stay {V : Type} {len p : Nat} (hp : p ≤ len) (t : PTree V) :
    ResFits len p (.ok t p) := by
  intro t' q h
  cases h
  exact ⟨Nat.le_refl p, hp⟩

theorem ResFits.step {V : Type} {len p : Nat} (hp : p < len) (t : PTree V) :
    ResFits len p (.ok t (p + 1)) := by
  intro t' q h
  cases h
  exact ⟨Nat.le_succ p, Nat.succ_le_of_lt hp⟩

theorem ResFits.widen {V : Type} {len p q : Nat} {r : Res V} (hpq : p ≤ q) (h : ResFits len q r) :
    ResFits len p r := by
  intro t q' hr
  have h' := h t q' hr
  exact ⟨Nat.le_trans hpq h'.1, h'.2⟩

theorem ResFits.retag {V : Type} {len p q : Nat} {t : PTree V} (h : ResFits len p (.ok t q))
    (t' : PTree V) : ResFits len p (.ok t' q) := by
  intro t'' q' hr
  cases hr
  exact h t q rfl

theorem Fits.widen {V : Type} {len p q : Nat} {o : Option (Res V)} (hpq : p ≤ q)
    (h : Fits len q o) : Fits len p o :=
  fun r hr => ResFits.widen hpq (h r hr)

theorem lt_of_getElem?_some {α : Type} {l : List α} {p : Nat} {a : α} (h : l[p]? = some a) :
    p < l.length := by
  by_cases hp : p < l.length
  · exact hp
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hp)] at h
    cases h

theorem lt_of_kindAt {toks : List Tok} {p : Nat} {k : TokenKind} (h : kindAt toks p = some k) :
    p < toks.length := by
  unfold kindAt at h
  cases ht : toks[p]? with
  | none => rw [ht] at h; cases h
  | some t => exact lt_of_getElem?_some ht

theorem lt_of_softAt {src : List Nat} {toks : List Tok} {p : Nat} {w : List Nat}
    (h : softAt src toks p w = true) : p < toks.length := by
  unfold softAt at h
  cases ht : toks[p]? with
  | none => rw [ht] at h; cases h
  | some t => exact lt_of_getElem?_some ht

theorem iterate_fits {V : Type} {len : Nat} {step : Nat → Option (Res V)}
    (hs : ∀ q, q ≤ len → Fits len q (step q)) :
    ∀ k p acc, p ≤ len → Fits len p (iterate step k p acc) := by
  intro k
  induction k with
  | zero => intro p acc _; exact Fits.none
  | succ k ih =>
    intro p acc hp
    simp only [iterate]
    apply Fits.bind (hs p hp)
    intro a ha
    cases a with
    | ok t q =>
      have hq := ha t q rfl
      by_cases hpq : p < q
      · simp only [hpq, ↓reduceIte]
        exact Fits.widen hq.1 (ih q _ hq.2)
      · simp only [hpq, ↓reduceIte]
        exact Fits.some (ResFits.stay hp _)
    | error => exact Fits.some ResFits.error
    | fail => exact Fits.some (ResFits.stay hp _)
    | cutFail => exact Fits.some (ResFits.stay hp _)

theorem growLoop_fits {V : Type} {len p : Nat} {round : Res V → Option (Res V)}
    (hr : ∀ b, ResFits len p b → Fits len p (round b)) :
    ∀ k best e, ResFits len p best → Fits len p (growLoop round k best e) := by
  intro k
  induction k with
  | zero => intro best e _; exact Fits.none
  | succ k ih =>
    intro best e hb
    simp only [growLoop]
    apply Fits.bind (hr best hb)
    intro a ha
    cases a with
    | ok t q =>
      by_cases hq : e < q
      · simp only [hq, ↓reduceIte]
        exact ih _ q ha
      · simp only [hq, ↓reduceIte]
        exact Fits.some hb
    | error => exact Fits.some ResFits.error
    | fail => exact Fits.some hb
    | cutFail => exact Fits.some hb

theorem afterSep_fits {V : Type} {len p : Nat} {s : Option (Res V)} {k : Nat → Option (Res V)}
    (hs : Fits len p s) (hk : ∀ q, p ≤ q → q ≤ len → Fits len q (k q)) :
    Fits len p (afterSep s k) := by
  simp only [afterSep]
  apply Fits.bind hs
  intro a ha
  cases a with
  | ok t q =>
    have hq := ha t q rfl
    exact Fits.widen hq.1 (hk q hq.1 hq.2)
  | error => exact Fits.some ResFits.error
  | fail => exact Fits.some ResFits.fail
  | cutFail => exact Fits.some ResFits.fail

theorem optRes_fits {V : Type} {len p : Nat} (hp : p ≤ len) (r : Res V) (h : ResFits len p r) :
    ResFits len p (optRes p r) := by
  cases r with
  | ok t q => exact ResFits.retag h _
  | error => exact ResFits.error
  | fail => exact ResFits.stay hp _
  | cutFail => exact ResFits.stay hp _

theorem aheadRes_fits {V : Type} {len p : Nat} (hp : p ≤ len) (r : Res V) :
    ResFits len p (aheadRes p r) := by
  cases r with
  | ok t q => exact ResFits.stay hp _
  | error => exact ResFits.error
  | fail => exact ResFits.fail
  | cutFail => exact ResFits.fail

theorem notAheadRes_fits {V : Type} {len p : Nat} (hp : p ≤ len) (r : Res V) :
    ResFits len p (notAheadRes p r) := by
  cases r with
  | ok t q => exact ResFits.fail
  | error => exact ResFits.error
  | fail => exact ResFits.stay hp _
  | cutFail => exact ResFits.stay hp _

theorem plusRes_fits {V : Type} {len p : Nat} (r : Res V) (h : ResFits len p r) :
    ResFits len p (plusRes r) := by
  unfold plusRes
  split
  · exact ResFits.fail
  · exact h

theorem ruleRes_fits {R V : Type} {len p : Nat} (g : Grammar R V) (src : List Nat) (toks : List Tok) (r : R)
    (res : Res V) (h : ResFits len p res) : ResFits len p (ruleRes g src toks r p res) := by
  cases res with
  | ok t q => exact ResFits.retag h _
  | error => exact ResFits.error
  | fail => exact ResFits.fail
  | cutFail => exact ResFits.fail

def SeedFits {R V : Type} (len : Nat) (seeds : Seeds R V) : Prop :=
  ∀ x ∈ seeds, ResFits len x.2.1 x.2.2

theorem seedFor_fits {R V : Type} [DecidableEq R] {len : Nat} :
    ∀ {seeds : Seeds R V} {r : R} {p : Nat} {s : Res V}, SeedFits len seeds →
      seedFor seeds r p = some s → ResFits len p s
  | [], _, _, _, _, h => nomatch h
  | (r0, p0, s0) :: rest, r, p, s, hs, h => by
    unfold seedFor at h
    by_cases he : r0 = r ∧ p0 = p
    · simp only [he, and_self, ↓reduceIte, Option.some.injEq] at h
      obtain ⟨_, hp⟩ := he
      subst hp
      subst h
      exact hs _ List.mem_cons_self
    · simp only [he, ↓reduceIte] at h
      exact seedFor_fits (fun x hx => hs x (List.mem_cons_of_mem _ hx)) h

theorem SeedFits.keep {R V : Type} [DecidableEq R] {len : Nat} {seeds : Seeds R V}
    (g : Grammar R V) (r : R) (h : SeedFits len seeds) : SeedFits len (g.keep r seeds) := by
  unfold Grammar.keep
  cases g.leader r with
  | none => exact fun x hx => by cases hx
  | some l => exact fun x hx => h x (List.mem_filter.mp hx).1

theorem SeedFits.cons {R V : Type} {len : Nat} {seeds : Seeds R V} {r : R} {p : Nat} {s : Res V}
    (hs : ResFits len p s) (h : SeedFits len seeds) : SeedFits len ((r, p, s) :: seeds) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hs
  · exact h x hx

section

variable {R V : Type} [DecidableEq R] (src : List Nat) (toks : List Tok)

mutual

theorem exec_fits {call : Nat → R → Option (Res V)}
    (hc : ∀ q r, q ≤ toks.length → Fits toks.length q (call q r)) {seeds : Seeds R V}
    (hs : SeedFits toks.length seeds) (e : Peg R) (p : Nat) (hp : p ≤ toks.length) :
    Fits toks.length p (exec src toks call seeds e p) :=
  match e with
  | .tok k => by
    simp only [exec]
    apply Fits.some
    split
    · next hk => exact ResFits.step (lt_of_kindAt hk) _
    · exact ResFits.fail
  | .soft w => by
    simp only [exec]
    apply Fits.some
    split
    · next hk => exact ResFits.step (lt_of_softAt hk) _
    · exact ResFits.fail
  | .forced k => by
    simp only [exec]
    apply Fits.some
    split
    · next hk => exact ResFits.step (lt_of_kindAt hk) _
    · exact ResFits.error
  | .cut => by simp only [exec]; exact Fits.some (ResFits.stay hp _)
  | .ref r => by
    simp only [exec]
    cases hseed : seedFor seeds r p with
    | some s => exact Fits.some (seedFor_fits hs hseed)
    | none => exact hc p r hp
  | .seq items => by simp only [exec]; exact execSeq_fits hc hs items false [] p hp
  | .choice alts => by simp only [exec]; exact execChoice_fits hc hs alts 0 p hp
  | .opt e => by
    simp only [exec]
    exact Fits.map (exec_fits hc hs e p hp) (optRes_fits hp)
  | .star e => by
    simp only [exec]
    exact iterate_fits (fun q hq => exec_fits hc hs e q hq) (toks.length + 1) p [] hp
  | .plus e => by
    simp only [exec]
    exact Fits.map (iterate_fits (fun q hq => exec_fits hc hs e q hq) (toks.length + 1) p [] hp)
      plusRes_fits
  | .gather sep e => by
    simp only [exec]
    apply Fits.bind (exec_fits hc hs e p hp)
    intro a ha
    cases a with
    | ok t q =>
      have hq := ha t q rfl
      exact Fits.widen hq.1 (iterate_fits
        (fun q hq => afterSep_fits (exec_fits hc hs sep q hq)
          (fun q' _ hq' => exec_fits hc hs e q' hq')) (toks.length + 1) q [t] hq.2)
    | error => exact Fits.some ResFits.error
    | fail => exact Fits.some ResFits.fail
    | cutFail => exact Fits.some ResFits.fail
  | .ahead e => by
    simp only [exec]
    exact Fits.map (exec_fits hc hs e p hp) (fun r _ => aheadRes_fits hp r)
  | .notAhead e => by
    simp only [exec]
    exact Fits.map (exec_fits hc hs e p hp) (fun r _ => notAheadRes_fits hp r)
termination_by structural e

theorem execSeq_fits {call : Nat → R → Option (Res V)}
    (hc : ∀ q r, q ≤ toks.length → Fits toks.length q (call q r)) {seeds : Seeds R V}
    (hs : SeedFits toks.length seeds) (items : List (Peg R)) (cut : Bool) (acc : List (PTree V))
    (p : Nat) (hp : p ≤ toks.length) :
    Fits toks.length p (execSeq src toks call seeds items cut acc p) :=
  match items with
  | [] => by simp only [execSeq]; exact Fits.some (ResFits.stay hp _)
  | e :: rest => by
    simp only [execSeq]
    apply Fits.bind (exec_fits hc hs e p hp)
    intro a ha
    cases a with
    | ok t q =>
      have hq := ha t q rfl
      exact Fits.widen hq.1 (execSeq_fits hc hs rest _ _ q hq.2)
    | error => exact Fits.some ResFits.error
    | fail => exact Fits.some (by split <;> first | exact ResFits.cutFail | exact ResFits.fail)
    | cutFail => exact Fits.some (by split <;> first | exact ResFits.cutFail | exact ResFits.fail)
termination_by structural items

theorem execChoice_fits {call : Nat → R → Option (Res V)}
    (hc : ∀ q r, q ≤ toks.length → Fits toks.length q (call q r)) {seeds : Seeds R V}
    (hs : SeedFits toks.length seeds) (alts : List (Peg R)) (i : Nat) (p : Nat)
    (hp : p ≤ toks.length) :
    Fits toks.length p (execChoice src toks call seeds alts i p) :=
  match alts with
  | [] => by simp only [execChoice]; exact Fits.some ResFits.fail
  | a :: rest => by
    simp only [execChoice]
    apply Fits.bind (exec_fits hc hs a p hp)
    intro x hx
    cases x with
    | ok t q => exact Fits.some (ResFits.retag hx _)
    | error => exact Fits.some ResFits.error
    | fail => exact execChoice_fits hc hs rest _ p hp
    | cutFail => exact Fits.some ResFits.fail
termination_by structural alts

end

variable (g : Grammar R V)

theorem run_fits : ∀ n seeds p r, SeedFits toks.length seeds → p ≤ toks.length →
    Fits toks.length p (run g src toks n seeds p r) := by
  intro n
  induction n with
  | zero => intro seeds p r _ _; exact Fits.none
  | succ n ih =>
    intro seeds p r hs hp
    rw [run_succ src toks g]
    split
    · apply growLoop_fits _ _ .fail p ResFits.fail
      intro best hb
      have hseed := SeedFits.cons (r := r) hb (hs.keep g r)
      exact Fits.map (exec_fits src toks (fun q r' hq => ih _ q r' hseed hq) hseed _ p hp)
        (ruleRes_fits g src toks r)
    · have hseed := hs.keep g r
      exact Fits.map (exec_fits src toks (fun q r' hq => ih _ q r' hseed hq) hseed _ p hp)
        (ruleRes_fits g src toks r)

theorem run_bounds {n p : Nat} {seeds : Seeds R V} {r : R} {t : PTree V} {q : Nat}
    (hs : SeedFits toks.length seeds) (hp : p ≤ toks.length)
    (h : run g src toks n seeds p r = some (.ok t q)) : p ≤ q ∧ q ≤ toks.length :=
  run_fits src toks g n seeds p r hs hp _ h t q rfl

theorem parseRule_bounds {n p : Nat} {r : R} {v : V} {q : Nat} (hp : p ≤ toks.length)
    (h : parseRule g src toks n r p = some (.matched v q)) : p ≤ q ∧ q ≤ toks.length := by
  unfold parseRule at h
  cases hr : run g src toks n [] p r with
  | none => rw [hr] at h; cases h
  | some res =>
    rw [hr] at h
    cases res with
    | ok t q' =>
      have hb := run_bounds src toks g (fun _ hx => by cases hx) hp hr
      cases t <;> simp only [Option.map_some, Res.outcome, Option.some.injEq,
        reduceCtorEq] at h
      cases h
      exact hb
    | error => simp only [Option.map_some, Res.outcome, Option.some.injEq, reduceCtorEq] at h
    | fail => simp only [Option.map_some, Res.outcome, Option.some.injEq, reduceCtorEq] at h
    | cutFail => simp only [Option.map_some, Res.outcome, Option.some.injEq, reduceCtorEq] at h

end

end Spec
