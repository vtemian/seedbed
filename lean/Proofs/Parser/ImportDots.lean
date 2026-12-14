import Proofs.Parser.ImportTotal
import Proofs.Parser.Assign
import Proofs.Parser.Factor
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def dotScan (toks : List Spec.Tok) : Nat → Nat → Nat → Nat × Nat
  | 0, p, c => (p, c)
  | k + 1, p, c =>
    match Spec.kindAt toks p with
    | some .Dot => dotScan toks k (p + 1) (c + 1)
    | some .Ellipsis => dotScan toks k (p + 1) (c + 3)
    | _ => (p, c)

theorem dotScan_dot (toks : List Spec.Tok) (k p c : Nat) (h : Spec.kindAt toks p = some .Dot) :
    dotScan toks (k + 1) p c = dotScan toks k (p + 1) (c + 1) := by
  simp only [dotScan, h]

theorem dotScan_ellipsis (toks : List Spec.Tok) (k p c : Nat) (h : Spec.kindAt toks p = some .Ellipsis) :
    dotScan toks (k + 1) p c = dotScan toks k (p + 1) (c + 3) := by
  simp only [dotScan, h]

theorem dotScan_stop (toks : List Spec.Tok) (k p c : Nat) (h1 : Spec.kindAt toks p ≠ some .Dot)
    (h2 : Spec.kindAt toks p ≠ some .Ellipsis) : dotScan toks (k + 1) p c = (p, c) := by
  simp only [dotScan]

theorem skip_dots_loop_scan (toks : alloc.vec.Vec token.Token) (s : Parser) (at_pos dots : Usize)
    (hg : Good toks s) (hp : at_pos.val ≤ toks.val.length)
    (hc : dots.val + 3 * (toks.val.length - at_pos.val) ≤ Usize.max) :
    import.skip_dots_loop s at_pos dots ⦃ r => ∃ v, r = .Ok v ∧ ∀ k, toks.val.length + 1 ≤ at_pos.val + k →
      (v.1.val, v.2.val) = dotScan (specToks toks) k at_pos.val dots.val ⦄ := by
  unfold import.skip_dots_loop
  have ht := hg.1
  step with at_kind_spec s at_pos .Dot (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b, hb⟩
  split
  · rename_i hb1
    obtain ⟨hlt, hk⟩ := hb.mp hb1
    have hk' := kindAt_of_at toks s at_pos.val .Dot ht hlt hk
    rw [ht] at hlt
    step as ⟨o, ho⟩
    cases o with
    | none => simp only [] at ho; scalar_tac
    | some z =>
      obtain ⟨-, hz, -⟩ := ho
      simp only []
      step as ⟨a1, ha1⟩
      step with skip_dots_loop_scan toks s a1 z hg (by scalar_tac) (by scalar_tac) as ⟨r, v, hr1, hv⟩
      subst hr1
      refine ⟨v, rfl, fun k hk2 => ?_⟩
      cases k with
      | zero => scalar_tac
      | succ k =>
        rw [dotScan_dot _ _ _ _ hk']
        have h := hv k (by scalar_tac)
        rw [hz, ha1] at h
        exact h
  · rename_i hb1
    have hk1 := kindAt_of_not_at toks s at_pos.val .Dot ht (fun h => hb1 (hb.mpr h))
    step with at_kind_spec s at_pos .Ellipsis (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b2, hb2⟩
    split
    · rename_i hb3
      obtain ⟨hlt, hk⟩ := hb2.mp hb3
      have hk' := kindAt_of_at toks s at_pos.val .Ellipsis ht hlt hk
      rw [ht] at hlt
      step as ⟨o, ho⟩
      cases o with
      | none => simp only [] at ho; scalar_tac
      | some z =>
        obtain ⟨-, hz, -⟩ := ho
        simp only []
        step as ⟨a1, ha1⟩
        step with skip_dots_loop_scan toks s a1 z hg (by scalar_tac) (by scalar_tac) as ⟨r, v, hr1, hv⟩
        subst hr1
        refine ⟨v, rfl, fun k hk2 => ?_⟩
        cases k with
        | zero => scalar_tac
        | succ k =>
          rw [dotScan_ellipsis _ _ _ _ hk']
          have h := hv k (by scalar_tac)
          rw [hz, ha1] at h
          exact h
    · rename_i hb3
      have hk2 := kindAt_of_not_at toks s at_pos.val .Ellipsis ht (fun h => hb3 (hb2.mpr h))
      simp only [WP.spec_ok]
      refine ⟨(at_pos, dots), rfl, fun k hk3 => ?_⟩
      cases k with
      | zero => scalar_tac
      | succ k => rw [dotScan_stop _ _ _ _ hk1 hk2]
termination_by toks.val.length - at_pos.val
decreasing_by all_goals (simp_all; scalar_tac)

theorem skip_dots_scan (toks : alloc.vec.Vec token.Token) (s : Parser) (pos count : Usize)
    (hg : Good toks s) (hp : pos.val ≤ toks.val.length)
    (hc : count.val + 3 * (toks.val.length - pos.val) ≤ Usize.max) :
    import.skip_dots s pos count ⦃ r => ∃ v, r = .Ok v ∧ ∀ k, toks.val.length + 1 ≤ pos.val + k →
      (v.1.val, v.2.val) = dotScan (specToks toks) k pos.val count.val ⦄ := by
  unfold import.skip_dots
  exact skip_dots_loop_scan toks s pos count hg hp hc

section
variable (src : List Nat) (toks : List Spec.Tok) (call : Nat → Spec.Rule → Option (Spec.Res Spec.Value))
  (seeds : Spec.Seeds Spec.Rule Spec.Value) (p : Nat)

theorem exec_dots_dot (h : Spec.kindAt toks p = some .Dot) :
    Spec.exec src toks call seeds (.choice [.tok .Dot, .tok .Ellipsis]) p =
      some (.ok (.alt 0 (.tok p)) (p + 1)) := by
  simp [Spec.exec, Spec.execChoice, h]

theorem exec_dots_ellipsis (h : Spec.kindAt toks p = some .Ellipsis) :
    Spec.exec src toks call seeds (.choice [.tok .Dot, .tok .Ellipsis]) p =
      some (.ok (.alt 1 (.tok p)) (p + 1)) := by
  simp [Spec.exec, Spec.execChoice, h]

theorem exec_dots_stop (h1 : Spec.kindAt toks p ≠ some .Dot) (h2 : Spec.kindAt toks p ≠ some .Ellipsis) :
    Spec.exec src toks call seeds (.choice [.tok .Dot, .tok .Ellipsis]) p = some .fail := by
  simp [Spec.exec, Spec.execChoice, h1, h2]

end

theorem kindAt_lt (toks : List Spec.Tok) (p : Nat) (k : token.TokenKind) (h : Spec.kindAt toks p = some k) :
    p < toks.length := by
  unfold Spec.kindAt at h
  cases hp : toks[p]? with
  | none => simp [hp] at h
  | some t => exact (List.getElem?_eq_some_iff.mp hp).1

theorem star_dots_iterate (src : List Nat) (toks : List Spec.Tok)
    (call : Nat → Spec.Rule → Option (Spec.Res Spec.Value)) (seeds : Spec.Seeds Spec.Rule Spec.Value) :
    ∀ k p c (acc : List (Spec.PTree Spec.Value)), p ≤ toks.length → toks.length + 1 ≤ p + k →
      ∃ items, Spec.iterate (fun q => Spec.exec src toks call seeds
        (.choice [.tok .Dot, .tok .Ellipsis]) q) k p acc =
        some (.ok (.list (acc ++ items)) (dotScan toks k p c).1) ∧
        Spec.dotCount items + c = (dotScan toks k p c).2 := by
  intro k
  induction k with
  | zero => intro p c acc hp hk; scalar_tac
  | succ k ih =>
    intro p c acc hp hk
    by_cases h1 : Spec.kindAt toks p = some .Dot
    · have hl := kindAt_lt toks p _ h1
      obtain ⟨items, hi, hc⟩ := ih (p + 1) (c + 1) (acc ++ [.alt 0 (.tok p)]) (by scalar_tac) (by scalar_tac)
      refine ⟨.alt 0 (.tok p) :: items, ?_, ?_⟩
      · rw [dotScan_dot _ _ _ _ h1]
        simp only [Spec.iterate, exec_dots_dot src toks call seeds p h1, Option.bind_some]
        simp only [Nat.lt_succ_self, ↓reduceIte, hi]
        simp
      · rw [dotScan_dot _ _ _ _ h1]
        simp only [Spec.dotCount]
        scalar_tac
    by_cases h2 : Spec.kindAt toks p = some .Ellipsis
    · have hl := kindAt_lt toks p _ h2
      obtain ⟨items, hi, hc⟩ := ih (p + 1) (c + 3) (acc ++ [.alt 1 (.tok p)]) (by scalar_tac) (by scalar_tac)
      refine ⟨.alt 1 (.tok p) :: items, ?_, ?_⟩
      · rw [dotScan_ellipsis _ _ _ _ h2]
        simp only [Spec.iterate, exec_dots_ellipsis src toks call seeds p h2, Option.bind_some]
        simp only [Nat.lt_succ_self, ↓reduceIte, hi]
        simp
      · rw [dotScan_ellipsis _ _ _ _ h2]
        simp only [Spec.dotCount]
        scalar_tac
    · refine ⟨[], ?_, ?_⟩
      · rw [dotScan_stop _ _ _ _ h1 h2]
        simp [Spec.iterate, exec_dots_stop src toks call seeds p h1 h2]
      · rw [dotScan_stop _ _ _ _ h1 h2]
        simp [Spec.dotCount]

theorem star_dots_exec (src : List Nat) (toks : List Spec.Tok)
    (call : Nat → Spec.Rule → Option (Spec.Res Spec.Value)) (seeds : Spec.Seeds Spec.Rule Spec.Value)
    (p : Nat) (hp : p ≤ toks.length) :
    ∃ items, Spec.exec src toks call seeds (.star (.choice [.tok .Dot, .tok .Ellipsis])) p =
      some (.ok (.list items) (dotScan toks (toks.length + 1) p 0).1) ∧
      Spec.dotCount items = (dotScan toks (toks.length + 1) p 0).2 := by
  obtain ⟨items, h1, h2⟩ := star_dots_iterate src toks call seeds (toks.length + 1) p 0 [] hp (by scalar_tac)
  exact ⟨items, by simpa [Spec.exec] using h1, by simpa using h2⟩

end seedbed_python.parser
