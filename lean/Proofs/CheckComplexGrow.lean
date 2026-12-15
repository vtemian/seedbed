import Proofs.CheckComplexScan
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

def Closed (v : View) (src : List Nat) (m : List Bool) : Prop :=
  ∀ j : Nat, m[j]? = some true → Good v src m j

def GrowPost (v : View) (root : tree.NodeId) (src : List Nat) (m0 : List Bool)
    (r : core.result.Result Unit error.ParseError) (m' : List Bool) : Prop :=
  Mono m0 m' ∧ RS v root m' ∧ (r = .Ok () → Closed v src m') ∧
    (∀ e, r = .Err e → (∃ o, e = .InvalidSyntax o) ∧ ∃ id, Rch v root id ∧ Self v src id)

theorem grow_measure (L b a : Nat) (hb : b ≤ a) (ha : a ≤ L) (d : Bool) (hd : d = true ↔ a ≠ b) :
    (L - a) + (if d = true then 1 else 0) < (L - b) + 1 := by
  cases d
  · simp
    scalar_tac
  · have : a ≠ b := hd.1 rfl
    simp
    scalar_tac

theorem grow_loop_eq (h32 : U32.max < Usize.max) (source : Slice U8) (arena : tree.Tree)
    (hH : ∃ k n, meaning (treeView arena) k arena.root = some n) :
    ∀ (n : Nat) (marks : Slice Bool) (before : Usize) (changed : Bool),
    (marks.val.length - before.val) + (if changed then 1 else 0) = n →
    before.val = marks.val.count true → marks.val.length = arena.nodes.val.length →
    RS (treeView arena) arena.root marks.val →
    (changed = false → Closed (treeView arena) (specSrc source) marks.val) →
    check.grow_marks_loop source arena marks before changed ⦃ ra =>
      GrowPost (treeView arena) arena.root (specSrc source) marks.val ra.1 ra.2.val ⦄ := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro marks before changed hn hb hlen hRS hcl
  unfold check.grow_marks_loop
  split
  next hch =>
    subst hch
    unfold check.scan_marked
    dsimp only
    have hl : (Slice.len marks).val = marks.val.length := Slice.len_val marks
    step with complex_scan_loop_eq h32 source arena hH _ marks (Slice.len marks) rfl (by scalar_tac) hlen
      hRS as ⟨r0, m1, hpost⟩
    obtain ⟨hm, hrs, h3, h4⟩ := hpost
    rcases r0 with u | e
    · cases u
      step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
      subst hcf
      step with count_marked_eq m1 as ⟨after, hafter⟩
      have hcm := count_mono marks.val m1.val hm.1 hm.2
      have hle2 : m1.val.count true ≤ m1.val.length := List.count_le_length
      have hbA : before.val ≤ after.val := by rw [hb, hafter]; exact hcm.1
      have haL : after.val ≤ marks.val.length := by rw [hafter, ← hm.1]; exact hle2
      have hd : ((after != before) = true) ↔ after.val ≠ before.val := by
        rw [bne_iff_ne]
        constructor
        · intro h hh
          exact h (UScalar.eq_of_val_eq hh)
        · intro h hh
          exact h (by rw [hh])
      have hcl2 : (after != before) = false → Closed (treeView arena) (specSrc source) m1.val := by
        intro hf
        have hne : ¬ ((after != before) = true) := by rw [hf]; simp
        have heq : after.val = before.val := by
          by_contra hc
          exact hne (hd.2 hc)
        have hc2 : marks.val.count true = m1.val.count true := by rw [← hb, ← hafter, heq]
        have hmm := hcm.2 hc2
        intro j hj
        have hj1 : m1.val[j]? = some true := hj
        rw [← hmm] at hj1
        have hjl : j < (Slice.len marks).val := by
          rw [hl]
          exact (List.getElem?_eq_some_iff.1 hj1).1
        exact h3 rfl j hjl hj1
      step with ih ((m1.val.length - after.val) + (if (after != before) = true then 1 else 0))
        (by
          have := grow_measure marks.val.length before.val after.val hbA haL (after != before) hd
          rw [← hn]
          have e : m1.val.length = marks.val.length := hm.1
          simp only [e]
          simpa using this)
        m1 after (after != before) rfl hafter (hm.1.trans hlen) hrs hcl2 as ⟨ra2, hpost2⟩
      obtain ⟨hm2, hrs2, h32', h42⟩ := hpost2
      exact ⟨Mono.trans hm hm2, hrs2, h32', h42⟩
    · step with core.result.Result.Insts.CoreOpsTry.branch_Err.spec as ⟨cf, hcf⟩
      subst hcf
      step with from_residual_err as ⟨r3, hr3⟩
      subst hr3
      refine ⟨hm, hrs, ?_, ?_⟩
      · intro h
        cases h
      · intro e' he'
        cases he'
        exact h4 e rfl
  next hfa =>
    have hfa' : changed = false := by simpa using hfa
    simp only [WP.spec_ok]
    refine ⟨Mono.refl _, hRS, fun _ => hcl hfa', fun e he => by cases he⟩

end seedbed_python.checkpass
