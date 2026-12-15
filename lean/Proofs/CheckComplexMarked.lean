import Proofs.CheckComplexVisit
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem visit_marked_eq (h32 : U32.max < Usize.max) (source : Slice U8) (arena : tree.Tree)
    (marks : Slice Bool) (index : Usize) (id : tree.NodeId) (hid : id.val = index.val) (k : Nat)
    (n : Spec.Node) (hm : meaning (treeView arena) (k + 1) id = some n) :
    check.visit_marked source arena marks index ⦃ ra =>
      Mk marks.val ra.2.val (kidsOf (treeView arena) id) ∧
        CheckResult (selfBad (specSrc source) n = true) ra.1 ⦄ := by
  obtain ⟨nd, hn, hL⟩ := lists_ok _ k id n hm
  unfold check.visit_marked
  step with kind_at_index_eq arena index as ⟨o, ho⟩
  have hn' : arena.nodes.val[index.val]? = some nd := by rw [← hid]; exact hn
  rw [hn'] at ho
  simp only [Option.map_some] at ho
  subst ho
  dsimp only
  rw [kidsOf_of hn]
  have hnP : (∀ p, nd.kind ≠ .Pattern p) → selfBad (specSrc source) n = false :=
    fun hp => selfBad_false hm hn (fun value => hp _) (fun ks ps r => hp _)
  rcases nd with ⟨kind, range⟩
  dsimp only at hnP hL hn ⊢
  cases kind with
  | Mod md =>
    unfold check.visit_kind
    step with mark_module_eq h32 arena marks md hL as ⟨m1, hm1⟩
    exact ⟨hm1, CheckResult.ok (by simp [hnP (fun p h => by cases h)])⟩
  | Stmt s =>
    unfold check.visit_kind
    step with mark_statement_eq h32 arena marks s hL as ⟨m1, hm1⟩
    exact ⟨hm1, CheckResult.ok (by simp [hnP (fun p h => by cases h)])⟩
  | MatchCase c =>
    unfold check.visit_kind
    step with mark_case_eq h32 arena marks c hL as ⟨m1, hm1⟩
    exact ⟨hm1, CheckResult.ok (by simp [hnP (fun p h => by cases h)])⟩
  | ExceptHandler hd =>
    unfold check.visit_kind
    step with mark_handler_eq h32 arena marks hd hL as ⟨m1, hm1⟩
    exact ⟨hm1, CheckResult.ok (by simp [hnP (fun p h => by cases h)])⟩
  | Pattern p =>
    unfold check.visit_kind
    exact visit_pattern_eq h32 source arena marks p id _ k n hn rfl hm hL
  | _ =>
    unfold check.visit_kind
    simp only [WP.spec_ok]
    exact ⟨by simpa [kidsKind] using Mk.refl marks.val,
      CheckResult.ok (by simp [hnP (fun p h => by cases h)])⟩

end seedbed_python.checkpass
