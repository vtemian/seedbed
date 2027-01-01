import Spec.PHP.Boundaries
import Spec.PHP.Full.Lookahead

namespace Spec.PHP.Full.Lookahead

def ampKind (q : Gap.States) (pos : Nat) (s : Source) : Nat :=
  if (best .amp q true pos s).isSome then 409 else 410

theorem amp_read (pos : Nat) (s : Source) :
    read .amp pos s = (ampKind Gap.initial pos s, pos) := by
  rw [read.eq_def, find_eq, show (Goal.amp == Goal.amp) = true from rfl, ampKind]
  cases best .amp Gap.initial true pos s <;> rfl

theorem amp_dead {q : Gap.States} (h : Gap.live q = false) (pos : Nat) (s : Source) :
    ampKind q pos s = 410 := by
  rw [ampKind, dead h]
  rfl

theorem amp_cons (q : Gap.States) (pos b : Nat) (rest : Source) :
    ampKind q pos (b :: rest) =
      if q.ready && follows .amp (b :: rest) then 409
      else ampKind (Gap.advance q b) (pos + 1) rest := by
  simp only [ampKind, best, Bool.and_true]
  cases best .amp (Gap.advance q b) true (pos + 1) rest <;>
    cases (q.ready && follows .amp (b :: rest)) <;> rfl

theorem amp_bytes (s : Source) :
    follows .amp s = (byteIs s 0 36 || (byteIs s 0 46 && byteIs s 1 46 && byteIs s 2 46)) := by
  apply Bool.eq_iff_iff.mpr
  match s with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ =>
    simp [follows, byteIs, readByte, and_assoc]

end Spec.PHP.Full.Lookahead
