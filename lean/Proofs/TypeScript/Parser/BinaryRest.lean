import Proofs.TypeScript.Parser.BinaryForms
import Proofs.TypeScript.Parser.Committed

namespace seedbed_typescript.parser.binary

open Spec.TypeScript Spec.TypeScript.Initial

theorem rest_end {l : Level} {src : Source} {ctx : Context} {depth pos : Nat} {e : Failure}
    (left : Node) (n : Nat) (hop : operatorReply l src ctx depth pos = .fail e) :
    restReply l src ctx depth pos (n + 1) left =
      match e with
      | .miss => .hit left pos {}
      | reason => .fail reason := by
  rw [restReply, gather]
  cases e <;> simp [pairReply, hop, bindReply, markReply, Derivation.append]

theorem rest_incomplete {l : Level} {src : Source} {ctx : Context} {depth pos q : Nat}
    {op : Token} {tr : Derivation} {e : Failure} (left : Node) (n : Nat)
    (hop : operatorReply l src ctx depth pos = .hit op q tr)
    (hr : l.operand (run grammar src depth) ctx q = .fail e) :
    restReply l src ctx depth pos (n + 1) left = cutReply q (.fail e) := by
  rw [restReply, gather]
  cases e <;> simp [pairReply, hop, bindReply, hr, cutReply, markReply]

theorem rest_next {l : Level} {src : Source} {ctx : Context} {depth pos q stop : Nat}
    {op : Token} {right : Node} {tr rest : Derivation} (left : Node) (n : Nat)
    (hop : operatorReply l src ctx depth pos = .hit op q tr)
    (hr : l.operand (run grammar src depth) ctx q = .hit right stop rest) (hp : pos < stop) :
    restReply l src ctx depth pos (n + 1) left =
      bindReply (.hit () stop { tr.append rest with
        marks := ⟨l.rule, l.label, pos, stop⟩ :: (tr.append rest).marks })
        (fun _ _ => restReply l src ctx depth stop n (binaryNode l left (op, right))) := by
  have pair : pairReply l src ctx depth pos = .hit (op, right) stop { tr.append rest with
      marks := ⟨l.rule, l.label, pos, stop⟩ :: (tr.append rest).marks } := by
    simp [pairReply, hop, bindReply, hr, cutReply, markReply, Derivation.append]
  unfold restReply
  rw [gather, pair]
  cases he : gather (pairReply l src ctx depth) stop n <;>
    simp [bindReply, he, Nat.not_le.mpr hp, Derivation.append]

private theorem gather_ne_miss {α : Type} (step : Nat → Reply α) (pos n : Nat) :
    gather step pos n ≠ .fail .miss := by
  induction n generalizing pos with
  | zero => simp [gather]
  | succ n ih =>
    rw [gather]
    cases step pos with
    | fail reason => cases reason <;> simp
    | hit x q tr =>
      by_cases h : q ≤ pos
      · simp [h]
      · specialize ih q
        cases he : gather step q n <;> simp [he, h] at ih ⊢
        exact ih

theorem rest_ne_miss (l : Level) (src : Source) (ctx : Context) (depth pos n : Nat)
    (left : Node) : restReply l src ctx depth pos n left ≠ .fail .miss := by
  unfold restReply
  apply bindReply_ne_miss (gather_ne_miss _ _ _)
  intro rest stop
  simp

end seedbed_typescript.parser.binary
