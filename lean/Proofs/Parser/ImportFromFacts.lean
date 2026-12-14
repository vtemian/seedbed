import Proofs.Parser.ImportFromDefs
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem dotScan_ge (toks : List Spec.Tok) : ∀ k p c, p ≤ (dotScan toks k p c).1 := by
  intro k
  induction k with
  | zero => intro p c; simp [dotScan]
  | succ k ih =>
    intro p c
    by_cases h1 : Spec.kindAt toks p = some .Dot
    · rw [dotScan_dot _ _ _ _ h1]
      have := ih (p + 1) (c + 1)
      scalar_tac
    by_cases h2 : Spec.kindAt toks p = some .Ellipsis
    · rw [dotScan_ellipsis _ _ _ _ h2]
      have := ih (p + 1) (c + 3)
      scalar_tac
    · rw [dotScan_stop _ _ _ _ h1 h2]

theorem dotScan_lt (toks : List Spec.Tok) (hl : 0 < toks.length)
    (h1 : Spec.kindAt toks (toks.length - 1) ≠ some .Dot)
    (h2 : Spec.kindAt toks (toks.length - 1) ≠ some .Ellipsis) :
    ∀ k p c, p < toks.length → (dotScan toks k p c).1 < toks.length := by
  intro k
  induction k with
  | zero => intro p c hp; simpa [dotScan] using hp
  | succ k ih =>
    intro p c hp
    by_cases h3 : Spec.kindAt toks p = some .Dot
    · have hne : p ≠ toks.length - 1 := fun h => h1 (h ▸ h3)
      rw [dotScan_dot _ _ _ _ h3]
      exact ih (p + 1) (c + 1) (by scalar_tac)
    by_cases h4 : Spec.kindAt toks p = some .Ellipsis
    · have hne : p ≠ toks.length - 1 := fun h => h2 (h ▸ h4)
      rw [dotScan_ellipsis _ _ _ _ h4]
      exact ih (p + 1) (c + 3) (by scalar_tac)
    · rw [dotScan_stop _ _ _ _ h3 h4]
      exact hp

theorem star_dots_iter3 (toks : List Spec.Tok) :
    ∀ k p c (acc : List (Spec.PTree Spec.Value)), p ≤ toks.length → toks.length + 1 ≤ p + k →
      ∃ items, Spec.dotCount items + c = (dotScan toks k p c).2 ∧
        ((items = [] ∧ (dotScan toks k p c).1 = p) ∨ (items ≠ [] ∧ p < (dotScan toks k p c).1)) ∧
        ∀ (src : List Nat) call (seeds : Spec.Seeds Spec.Rule Spec.Value),
          Spec.iterate (fun q => Spec.exec src toks call seeds (.choice [.tok .Dot, .tok .Ellipsis]) q) k p acc =
            some (.ok (.list (acc ++ items)) (dotScan toks k p c).1) := by
  intro k
  induction k with
  | zero => intro p c acc hp hk; scalar_tac
  | succ k ih =>
    intro p c acc hp hk
    by_cases h1 : Spec.kindAt toks p = some .Dot
    · have hl := kindAt_lt toks p _ h1
      obtain ⟨items, hc, hne, hi⟩ := ih (p + 1) (c + 1) (acc ++ [.alt 0 (.tok p)]) (by scalar_tac) (by scalar_tac)
      refine ⟨.alt 0 (.tok p) :: items, ?_, ?_, fun src call seeds => ?_⟩
      · rw [dotScan_dot _ _ _ _ h1]
        simp only [Spec.dotCount]
        scalar_tac
      · rw [dotScan_dot _ _ _ _ h1]
        right
        refine ⟨by simp, ?_⟩
        have := dotScan_ge toks k (p + 1) (c + 1)
        scalar_tac
      · rw [dotScan_dot _ _ _ _ h1]
        simp only [Spec.iterate, exec_dots_dot src toks call seeds p h1, Option.bind_some]
        simp only [Nat.lt_succ_self, ↓reduceIte, hi src call seeds]
        simp
    by_cases h2 : Spec.kindAt toks p = some .Ellipsis
    · have hl := kindAt_lt toks p _ h2
      obtain ⟨items, hc, hne, hi⟩ := ih (p + 1) (c + 3) (acc ++ [.alt 1 (.tok p)]) (by scalar_tac) (by scalar_tac)
      refine ⟨.alt 1 (.tok p) :: items, ?_, ?_, fun src call seeds => ?_⟩
      · rw [dotScan_ellipsis _ _ _ _ h2]
        simp only [Spec.dotCount]
        scalar_tac
      · rw [dotScan_ellipsis _ _ _ _ h2]
        right
        refine ⟨by simp, ?_⟩
        have := dotScan_ge toks k (p + 1) (c + 3)
        scalar_tac
      · rw [dotScan_ellipsis _ _ _ _ h2]
        simp only [Spec.iterate, exec_dots_ellipsis src toks call seeds p h2, Option.bind_some]
        simp only [Nat.lt_succ_self, ↓reduceIte, hi src call seeds]
        simp
    · refine ⟨[], ?_, ?_, fun src call seeds => ?_⟩
      · rw [dotScan_stop _ _ _ _ h1 h2]
        simp [Spec.dotCount]
      · rw [dotScan_stop _ _ _ _ h1 h2]
        exact Or.inl ⟨rfl, rfl⟩
      · rw [dotScan_stop _ _ _ _ h1 h2]
        simp [Spec.iterate, exec_dots_stop src toks call seeds p h1 h2]

theorem star_dots3 (toks : List Spec.Tok) (p : Nat) (hp : p ≤ toks.length) :
    ∃ items, Spec.dotCount items = (dotScan toks (toks.length + 1) p 0).2 ∧
      ((items = [] ∧ (dotScan toks (toks.length + 1) p 0).1 = p) ∨
        (items ≠ [] ∧ p < (dotScan toks (toks.length + 1) p 0).1)) ∧
      ∀ (src : List Nat) call (seeds : Spec.Seeds Spec.Rule Spec.Value),
        Spec.exec src toks call seeds (.star (.choice [.tok .Dot, .tok .Ellipsis])) p =
          some (.ok (.list items) (dotScan toks (toks.length + 1) p 0).1) := by
  obtain ⟨items, hc, hn, hi⟩ := star_dots_iter3 toks (toks.length + 1) p 0 [] hp (by scalar_tac)
  exact ⟨items, by simpa using hc, hn, fun src call seeds => by simpa [Spec.exec] using hi src call seeds⟩

theorem plus_dots3 (toks : List Spec.Tok) (p : Nat) (hp : p ≤ toks.length) :
    ∃ items, Spec.dotCount items = (dotScan toks (toks.length + 1) p 0).2 ∧
      ((items = [] ∧ (dotScan toks (toks.length + 1) p 0).1 = p) ∨
        (items ≠ [] ∧ p < (dotScan toks (toks.length + 1) p 0).1)) ∧
      ∀ (src : List Nat) call (seeds : Spec.Seeds Spec.Rule Spec.Value),
        Spec.exec src toks call seeds (.plus (.choice [.tok .Dot, .tok .Ellipsis])) p =
          some (Spec.plusRes (.ok (.list items) (dotScan toks (toks.length + 1) p 0).1)) := by
  obtain ⟨items, hc, hn, hi⟩ := star_dots_iter3 toks (toks.length + 1) p 0 [] hp (by scalar_tac)
  exact ⟨items, by simpa using hc, hn, fun src call seeds => by
    have := hi src call seeds
    simp only [Spec.exec] at this ⊢
    rw [this]
    rfl⟩

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem sq_after_first (N2 : Spec.Rule) (k : token.TokenKind) (e : Nat) (hk : Spec.kindAt toks e = some k)
    (n : Nat) (v : Spec.Value) (rest' : List (Spec.Peg Spec.Rule)) (acc0 : List (Spec.PTree Spec.Value)) :
    kont st src toks n (.tok k :: .ref N2 :: rest') acc0 (.ok (.val v) e) =
      (Spec.run (Spec.grammar st) src toks n [] (e + 1) N2).bind
        (kont st src toks n rest' (acc0 ++ [.val v] ++ [.tok e])) := by
  simp only [kont, SQ_tok, hk, ↓reduceIte, SQ_ref]

theorem second_ev (N N2 : Spec.Rule) (q e : Nat) (v : Spec.Value) (k : token.TokenKind)
    (hk : Spec.kindAt toks e = some k) (rest' : List (Spec.Peg Spec.Rule))
    (acc0 : List (Spec.PTree Spec.Value)) (T : Spec.Res Spec.Value)
    (hsa : SpecAns st src toks N q (.matched v e))
    (hT : Eventually (fun n => (Spec.run (Spec.grammar st) src toks n [] (e + 1) N2).bind
      (kont st src toks n rest' (acc0 ++ [.val v] ++ [.tok e]))) T) :
    Eventually (fun n => (Spec.run (Spec.grammar st) src toks n [] q N).bind
      (kont st src toks n (.tok k :: .ref N2 :: rest') acc0)) T := by
  refine eventually_bind (ev_run hsa) ?_
  simp only [resOf, sq_after_first st src toks N2 k e hk]
  exact hT

theorem second_deep (N N2 : Spec.Rule) (q e : Nat) (v : Spec.Value) (k : token.TokenKind)
    (hk : Spec.kindAt toks e = some k) (rest' : List (Spec.Peg Spec.Rule))
    (acc0 : List (Spec.PTree Spec.Value)) (f : Nat)
    (hsa : SpecAns st src toks N q (.matched v e))
    (hr2 : Spec.run (Spec.grammar st) src toks f [] (e + 1) N2 = none) :
    (Spec.run (Spec.grammar st) src toks f [] q N).bind
      (kont st src toks f (.tok k :: .ref N2 :: rest') acc0) = none := by
  obtain ⟨n0, hn⟩ := hsa
  have h1 := run_of_parseRule (hn (max f n0) (Nat.le_max_right _ _))
  cases h : Spec.run (Spec.grammar st) src toks f [] q N with
  | none => rfl
  | some r =>
    have h2 := Spec.run_le src toks (Spec.grammar st) f (max f n0) (Nat.le_max_left _ _) [] q N r h
    rw [h1] at h2
    cases h2
    simp only [Option.bind_some, resOf, sq_after_first st src toks N2 k e hk, hr2, Option.bind_none]

end

theorem level_of_ok' (count : Usize) (h : count.val ≤ U32.max) :
    import.level_of count ⦃ r => ∃ v : U32, r = .Ok v ∧ v.val = count.val ⦄ := level_of_ok count h

end seedbed_python.parser
