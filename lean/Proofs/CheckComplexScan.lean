import Proofs.CheckComplexLoops
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

def Good (v : View) (src : List Nat) (m : List Bool) (j : Nat) : Prop :=
  ∀ id : tree.NodeId, id.val = j →
    (∀ c ∈ kidsOf v id, m[c.val]? = some true) ∧ ¬ Self v src id

def ScanPost (v : View) (root : tree.NodeId) (src : List Nat) (m0 : List Bool) (idx : Nat)
    (r : core.result.Result Unit error.ParseError) (m' : List Bool) : Prop :=
  Mono m0 m' ∧ RS v root m' ∧
    (r = .Ok () → ∀ j, j < idx → m0[j]? = some true → Good v src m' j) ∧
    (∀ e, r = .Err e → (∃ o, e = .InvalidSyntax o) ∧ ∃ id, Rch v root id ∧ Self v src id)

theorem scan_cont {v : View} {root id : tree.NodeId} {src : List Nat} {m0 m1 m' : List Bool}
    {i : Nat} {r : core.result.Result Unit error.ParseError}
    (hk : Mk m0 m1 (kidsOf v id)) (hid : id.val = i) (hlt : ∀ c ∈ kidsOf v id, c.val < m0.length)
    (hok : ¬ Self v src id) (IH : ScanPost v root src m1 i r m') :
    ScanPost v root src m0 (i + 1) r m' := by
  obtain ⟨hm, hrs, h3, h4⟩ := IH
  refine ⟨Mono.trans hk.mono' hm, hrs, fun hr j hj hj0 => ?_, h4⟩
  by_cases hji : j = i
  · subst hji
    intro id' hid'
    have : id' = id := node_ext (by rw [hid', hid])
    subst this
    refine ⟨fun c hc => hm.2 _ (hk.mem c hc (hlt c hc)), hok⟩
  · have hj' : j < i := by scalar_tac
    exact h3 hr j hj' (hk.mono j hj0)

theorem complex_scan_loop_eq (h32 : U32.max < Usize.max) (source : Slice U8) (arena : tree.Tree)
    (hH : ∃ k n, meaning (treeView arena) k arena.root = some n) :
    ∀ (n : Nat) (marks : Slice Bool) (index : Usize), index.val = n →
    index.val ≤ marks.val.length → marks.val.length = arena.nodes.val.length →
    RS (treeView arena) arena.root marks.val →
    check.scan_marked_loop source arena marks index ⦃ ra =>
      ScanPost (treeView arena) arena.root (specSrc source) marks.val index.val ra.1 ra.2.val ⦄ := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro marks index hn hi hlen hRS
  unfold check.scan_marked_loop
  split
  next hgt =>
    step as ⟨index1, hi1⟩
    have hi1' : index1.val < marks.val.length := by scalar_tac
    step as ⟨b, hb⟩
    split
    next hbt =>
      subst hbt
      have hbm : marks.val[index1.val]? = some true := by
        rw [List.getElem?_eq_getElem hi1', ← hb]
      obtain ⟨id, hid, hrch⟩ := hRS index1.val hbm
      step with visit_step h32 source arena marks index1 id hid hH hrch as ⟨r0, m1, hk, hlt, hok, herr⟩
      rcases r0 with u | e
      · cases u
        step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
        subst hcf
        have hl1 : m1.val.length = marks.val.length := hk.1
        step with ih index1.val (by scalar_tac) m1 index1 rfl (by scalar_tac) (by scalar_tac)
          (rs_step hk hrch hRS) as ⟨ra2, hpost⟩
        have e : index.val = index1.val + 1 := by scalar_tac
        rw [e]
        exact scan_cont hk hid (fun c hc => by rw [hlen]; exact hlt c hc) (hok rfl) hpost
      · step with core.result.Result.Insts.CoreOpsTry.branch_Err.spec as ⟨cf, hcf⟩
        subst hcf
        step with from_residual_err as ⟨r3, hr3⟩
        subst hr3
        refine ⟨hk.mono', rs_step hk hrch hRS, ?_, ?_⟩
        · intro h
          cases h
        · intro e' he'
          cases he'
          obtain ⟨h1, h2⟩ := herr e rfl
          exact ⟨h1, id, hrch, h2⟩
    next hbf =>
      have hbf' : b = false := by simpa using hbf
      subst hbf'
      step with ih index1.val (by scalar_tac) marks index1 rfl (by scalar_tac) hlen hRS as ⟨ra2, hpost⟩
      obtain ⟨hm, hrs, h3, h4⟩ := hpost
      have e : index.val = index1.val + 1 := by scalar_tac
      rw [e]
      refine ⟨hm, hrs, fun hr j hj hj0 => ?_, h4⟩
      by_cases hji : j = index1.val
      · subst hji
        rw [List.getElem?_eq_getElem hi1', ← hb] at hj0
        exact absurd hj0 (by intro h; cases h)
      · exact h3 hr j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hji) hj0
  next hle =>
    simp only [WP.spec_ok]
    refine ⟨Mono.refl _, hRS, fun _ j hj => ?_, fun e he => by cases he⟩
    have : index.val = 0 := by scalar_tac
    scalar_tac

end seedbed_python.checkpass
