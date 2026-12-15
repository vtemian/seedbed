import Proofs.CheckComplexStmt
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem visit_pattern_eq (h32 : U32.max < Usize.max) (source : Slice U8) (arena : tree.Tree)
    (marks : Slice Bool) (p : tree.Pattern) (id : tree.NodeId) (nd : tree.Node) (k : Nat)
    (n : Spec.Node) (hn : (treeView arena).nodes[id.val]? = some nd)
    (hk : nd.kind = .Pattern p) (hm : meaning (treeView arena) (k + 1) id = some n)
    (hL : lokKind (treeView arena) (.Pattern p)) :
    check.visit_pattern source arena marks p ⦃ ra =>
      Mk marks.val ra.2.val (kidsKind (treeView arena).lists (.Pattern p)) ∧
        CheckResult (selfBad (specSrc source) n = true) ra.1 ⦄ := by
  have hnv : ∀ value, p ≠ .MatchValue value → nd.kind ≠ .Pattern (.MatchValue value) := by
    intro value hp h
    rw [hk] at h
    exact hp (by injection h)
  have hnm : ∀ ks ps r, p ≠ .MatchMapping ks ps r → nd.kind ≠ .Pattern (.MatchMapping ks ps r) := by
    intro ks ps r hp h
    rw [hk] at h
    exact hp (by injection h)
  unfold check.visit_pattern
  cases p with
  | MatchValue value =>
    obtain ⟨vn, hv, rfl⟩ := fwd_mv hn hk hm
    step with check_complex_value_eq h32 source arena value vn k hv as ⟨r, hr⟩
    refine ⟨by simpa [kidsKind] using Mk.refl marks.val, ?_⟩
    exact hr.congr (by simp [selfBad])
  | MatchSingleton lit =>
    have hf := selfBad_false (src := specSrc source) hm hn (fun value h => hnv value (by simp) h)
      (fun ks ps r h => hnm ks ps r (by simp) h)
    simp only [WP.spec_ok]
    exact ⟨by simpa [kidsKind] using Mk.refl marks.val, CheckResult.ok (by simp [hf])⟩
  | MatchSequence ps =>
    have hf := selfBad_false (src := specSrc source) hm hn (fun value h => hnv value (by simp) h)
      (fun ks ps r h => hnm ks ps r (by simp) h)
    step with ml_eq h32 arena marks ps hL as ⟨m1, hm1⟩
    exact ⟨by simpa [kidsKind] using hm1, CheckResult.ok (by simp [hf])⟩
  | MatchMapping ks ps r =>
    obtain ⟨ids, As, hs, hmap, Ps, rfl⟩ := fwd_mm hn hk hm
    step with ml_eq h32 arena marks ps hL.2 as ⟨m1, hm1⟩
    simp only [check.check_complex_keys]
    step with check_complex_keys_loop_eq h32 source arena ks ids As k hs hmap _ 0#usize rfl
      (by simp) as ⟨r1, hr1⟩
    refine ⟨by simpa [kidsKind] using hm1, ?_⟩
    simpa [selfBad] using hr1
  | MatchClass cl ps att kps =>
    have hf := selfBad_false (src := specSrc source) hm hn (fun value h => hnv value (by simp) h)
      (fun ks ps r h => hnm ks ps r (by simp) h)
    step with ml_eq h32 arena marks ps hL.1 as ⟨m1, hm1⟩
    step with ml_eq h32 arena m1 kps hL.2 as ⟨m2, hm2⟩
    exact ⟨by simpa [kidsKind] using Mk.trans hm1 hm2, CheckResult.ok (by simp [hf])⟩
  | MatchStar nm =>
    have hf := selfBad_false (src := specSrc source) hm hn (fun value h => hnv value (by simp) h)
      (fun ks ps r h => hnm ks ps r (by simp) h)
    simp only [WP.spec_ok]
    exact ⟨by simpa [kidsKind] using Mk.refl marks.val, CheckResult.ok (by simp [hf])⟩
  | MatchAs q nm =>
    have hf := selfBad_false (src := specSrc source) hm hn (fun value h => hnv value (by simp) h)
      (fun ks ps r h => hnm ks ps r (by simp) h)
    step with mark_optional_eq h32 as ⟨m1, hm1⟩
    have e : optIds q = q.toList := by cases q <;> rfl
    exact ⟨by simpa [kidsKind, e] using hm1, CheckResult.ok (by simp [hf])⟩
  | MatchOr ps =>
    have hf := selfBad_false (src := specSrc source) hm hn (fun value h => hnv value (by simp) h)
      (fun ks ps r h => hnm ks ps r (by simp) h)
    step with ml_eq h32 arena marks ps hL as ⟨m1, hm1⟩
    exact ⟨by simpa [kidsKind] using hm1, CheckResult.ok (by simp [hf])⟩

end seedbed_python.checkpass
