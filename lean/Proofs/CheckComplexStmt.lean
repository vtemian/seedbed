import Proofs.CheckComplexPat
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

theorem mark_statement_eq (h32 : U32.max < Usize.max) (arena : tree.Tree) (marks : Slice Bool)
    (stmt : tree.Stmt) (h : lokKind (treeView arena) (.Stmt stmt)) :
    check.mark_statement arena marks stmt ⦃ m =>
      Mk marks.val m.val (kidsKind (treeView arena).lists (.Stmt stmt)) ⦄ := by
  unfold check.mark_statement
  cases stmt with
  | FunctionDef a b body c d e f =>
    step with ml_eq h32 arena marks body h as ⟨m1, hm1⟩
    simpa [kidsKind] using hm1
  | AsyncFunctionDef a b body c d e f =>
    step with ml_eq h32 arena marks body h as ⟨m1, hm1⟩
    simpa [kidsKind] using hm1
  | ClassDef a b c body d e =>
    step with ml_eq h32 arena marks body h as ⟨m1, hm1⟩
    simpa [kidsKind] using hm1
  | With a body b =>
    step with ml_eq h32 arena marks body h as ⟨m1, hm1⟩
    simpa [kidsKind] using hm1
  | AsyncWith a body b =>
    step with ml_eq h32 arena marks body h as ⟨m1, hm1⟩
    simpa [kidsKind] using hm1
  | Match a cases =>
    step with ml_eq h32 arena marks cases h as ⟨m1, hm1⟩
    simpa [kidsKind] using hm1
  | For a b body orelse c =>
    step with mark_branches_eq h32 arena marks body orelse h.1 h.2 as ⟨m1, hm1⟩
    simpa [kidsKind] using hm1
  | AsyncFor a b body orelse c =>
    step with mark_branches_eq h32 arena marks body orelse h.1 h.2 as ⟨m1, hm1⟩
    simpa [kidsKind] using hm1
  | While a body orelse =>
    step with mark_branches_eq h32 arena marks body orelse h.1 h.2 as ⟨m1, hm1⟩
    simpa [kidsKind] using hm1
  | If a body orelse =>
    step with mark_branches_eq h32 arena marks body orelse h.1 h.2 as ⟨m1, hm1⟩
    simpa [kidsKind] using hm1
  | Try body handlers orelse finalbody =>
    step with ml_eq h32 arena marks body h.1 as ⟨m1, hm1⟩
    step with ml_eq h32 arena m1 handlers h.2.1 as ⟨m2, hm2⟩
    step with ml_eq h32 arena m2 orelse h.2.2.1 as ⟨m3, hm3⟩
    step with ml_eq h32 arena m3 finalbody h.2.2.2 as ⟨m4, hm4⟩
    simpa [kidsKind] using Mk.trans (Mk.trans (Mk.trans hm1 hm2) hm3) hm4
  | TryStar body handlers orelse finalbody =>
    step with ml_eq h32 arena marks body h.1 as ⟨m1, hm1⟩
    step with ml_eq h32 arena m1 handlers h.2.1 as ⟨m2, hm2⟩
    step with ml_eq h32 arena m2 orelse h.2.2.1 as ⟨m3, hm3⟩
    step with ml_eq h32 arena m3 finalbody h.2.2.2 as ⟨m4, hm4⟩
    simpa [kidsKind] using Mk.trans (Mk.trans (Mk.trans hm1 hm2) hm3) hm4
  | _ =>
    simp only [WP.spec_ok]
    simpa [kidsKind] using Mk.refl marks.val

end seedbed_python.checkpass
