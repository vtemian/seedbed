import Proofs.CheckComplexLists
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem ml_eq (h32 : U32.max < Usize.max) (arena : tree.Tree) (marks : Slice Bool)
    (l : tree.NodeList) (h : LOk (treeView arena) l) :
    check.mark_list arena marks l ⦃ m => Mk marks.val m.val (sl (treeView arena).lists l) ⦄ := by
  obtain ⟨ids, hs⟩ := h
  have e : sl (treeView arena).lists l = ids := by simp [sl, hs]
  rw [e]
  exact mark_list_eq h32 arena marks l ids hs

theorem mark_branches_eq (h32 : U32.max < Usize.max) (arena : tree.Tree) (marks : Slice Bool)
    (body orelse : tree.NodeList) (h1 : LOk (treeView arena) body) (h2 : LOk (treeView arena) orelse) :
    check.mark_branches arena marks body orelse ⦃ m =>
      Mk marks.val m.val (sl (treeView arena).lists body ++ sl (treeView arena).lists orelse) ⦄ := by
  unfold check.mark_branches
  step with ml_eq h32 arena marks body h1 as ⟨m1, hm1⟩
  step with ml_eq h32 arena m1 orelse h2 as ⟨m2, hm2⟩
  exact Mk.trans hm1 hm2

theorem mark_module_eq (h32 : U32.max < Usize.max) (arena : tree.Tree) (marks : Slice Bool)
    (md : tree.Mod) (h : lokKind (treeView arena) (.Mod md)) :
    check.mark_module arena marks md ⦃ m =>
      Mk marks.val m.val (kidsKind (treeView arena).lists (.Mod md)) ⦄ := by
  cases md <;> unfold check.mark_module
  · step with ml_eq h32 arena marks _ h as ⟨m1, hm1⟩
    simpa [kidsKind] using hm1
  · step with ml_eq h32 arena marks _ h as ⟨m1, hm1⟩
    simpa [kidsKind] using hm1
  · simpa [kidsKind] using Mk.refl marks.val
  · simpa [kidsKind] using Mk.refl marks.val

theorem mark_case_eq (h32 : U32.max < Usize.max) (arena : tree.Tree) (marks : Slice Bool)
    (c : tree.MatchCase) (h : lokKind (treeView arena) (.MatchCase c)) :
    check.mark_case arena marks c ⦃ m =>
      Mk marks.val m.val (kidsKind (treeView arena).lists (.MatchCase c)) ⦄ := by
  unfold check.mark_case
  step with mark_eq h32 as ⟨m1, hm1⟩
  step with ml_eq h32 arena m1 c.body h as ⟨m2, hm2⟩
  simpa [kidsKind] using Mk.trans hm1 hm2

theorem mark_handler_eq (h32 : U32.max < Usize.max) (arena : tree.Tree) (marks : Slice Bool)
    (hd : tree.ExceptHandler) (h : lokKind (treeView arena) (.ExceptHandler hd)) :
    check.mark_handler arena marks hd ⦃ m =>
      Mk marks.val m.val (kidsKind (treeView arena).lists (.ExceptHandler hd)) ⦄ := by
  rcases hd with ⟨t, nm, body⟩
  unfold check.mark_handler
  step with ml_eq h32 arena marks body h as ⟨m1, hm1⟩
  simpa [kidsKind] using hm1

end seedbed_python.checkpass
