import Proofs.CheckComplexCheck
open Aeneas Aeneas.Std Result

namespace seedbed_python.checkpass

open parser

def LOk (v : View) (l : tree.NodeList) : Prop :=
  ∃ ids, slice v.lists l.start.val l.len.val = some ids

def lokKind (v : View) : tree.NodeKind → Prop
  | .Mod (.Module body _) => LOk v body
  | .Mod (.Interactive body) => LOk v body
  | .Stmt (.FunctionDef _ _ body _ _ _ _) => LOk v body
  | .Stmt (.AsyncFunctionDef _ _ body _ _ _ _) => LOk v body
  | .Stmt (.ClassDef _ _ _ body _ _) => LOk v body
  | .Stmt (.With _ body _) => LOk v body
  | .Stmt (.AsyncWith _ body _) => LOk v body
  | .Stmt (.For _ _ body orelse _) => LOk v body ∧ LOk v orelse
  | .Stmt (.AsyncFor _ _ body orelse _) => LOk v body ∧ LOk v orelse
  | .Stmt (.While _ body orelse) => LOk v body ∧ LOk v orelse
  | .Stmt (.If _ body orelse) => LOk v body ∧ LOk v orelse
  | .Stmt (.Match _ cases) => LOk v cases
  | .Stmt (.Try body handlers orelse finalbody) =>
    LOk v body ∧ LOk v handlers ∧ LOk v orelse ∧ LOk v finalbody
  | .Stmt (.TryStar body handlers orelse finalbody) =>
    LOk v body ∧ LOk v handlers ∧ LOk v orelse ∧ LOk v finalbody
  | .MatchCase c => LOk v c.body
  | .ExceptHandler (.ExceptHandler _ _ body) => LOk v body
  | .Pattern (.MatchMapping keys patterns _) => LOk v keys ∧ LOk v patterns
  | .Pattern (.MatchClass _ patterns _ kwd) => LOk v patterns ∧ LOk v kwd
  | .Pattern (.MatchSequence patterns) => LOk v patterns
  | .Pattern (.MatchOr patterns) => LOk v patterns
  | _ => True

theorem lists_ok (v : View) (k : Nat) (id : tree.NodeId) (n : Spec.Node)
    (hm : meaning v (k + 1) id = some n) :
    ∃ nd, v.nodes[id.val]? = some nd ∧ lokKind v nd.kind := by
  cases hnd : v.nodes[id.val]? with
  | none => simp [meaning, hnd] at hm
  | some nd =>
    refine ⟨nd, rfl, ?_⟩
    simp only [meaning, hnd] at hm
    rcases nd with ⟨kind, range⟩
    simp only []
    cases kind with
    | Mod m =>
      cases m with
      | Module b t => peel hm; simp_all [lokKind, LOk]
      | _ => simp at hm
    | Stmt s => cases s <;> first | (simp [lokKind]; done) | (peel hm; simp_all [lokKind, LOk])
    | ExceptHandler eh => cases eh; peel hm; simp_all [lokKind, LOk]
    | MatchCase c => peel hm; simp_all [lokKind, LOk]
    | Pattern p => cases p <;> first | (simp [lokKind]; done) | (peel hm; simp_all [lokKind, LOk])
    | _ => simp [lokKind]

end seedbed_python.checkpass
