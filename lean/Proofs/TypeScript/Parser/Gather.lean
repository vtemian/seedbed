import Proofs.TypeScript.Parser.SequenceEval

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

def gatherReply {α β : Type} (f : List α → Nat → β) (done : List α) (ans : Reply (List α)) :
    Reply β :=
  bindReply ans fun rest stop => .hit (f (done ++ rest) stop) stop {}

theorem gatherReply_next {α β : Type} {step : Nat → Reply α} {pos q : Nat} {x : α}
    {tr : Derivation} (f : List α → Nat → β) (done : List α) (n : Nat)
    (h : step pos = .hit x q tr) (hp : pos < q) :
    gatherReply f done (gather step pos (n + 1)) =
      bindReply (.hit () q tr) (fun _ _ => gatherReply f (done ++ [x]) (gather step q n)) := by
  rw [gather, h]
  cases he : gather step q n <;>
    simp [gatherReply, bindReply, he, Nat.not_le.mpr hp, Derivation.append]

end seedbed_typescript.parser
