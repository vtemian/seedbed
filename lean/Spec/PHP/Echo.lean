import Spec.PHP.Initial

namespace Spec.PHP.Initial

def echoWord (src : Source) : Bool :=
  decide ((src.take 4).map (fun c => c ||| 32) = [101, 99, 104, 111])

def echoKeyword (src : Source) : Bool := echoWord src && boundary (src.drop 4)

theorem echoKeyword_iff (src : Source) :
    echoKeyword src ↔ (src.take 4).map (fun c => c ||| 32) = [101, 99, 104, 111] ∧
      boundary (src.drop 4) := by
  simp [echoKeyword, echoWord]

theorem echoWord_length {src : Source} (h : echoWord src) : 4 ≤ src.length := by
  unfold echoWord at h
  have len := congrArg List.length (of_decide_eq_true h)
  rw [List.length_map, List.length_take] at len
  exact Nat.le_trans (Nat.le_of_eq len.symm) (Nat.min_le_right _ _)

theorem echoWord_chars {src : Source} (h : 4 ≤ src.length) :
    echoWord src = decide (src[0] ||| 32 = 101 ∧ src[1] ||| 32 = 99 ∧
      src[2] ||| 32 = 104 ∧ src[3] ||| 32 = 111) := by
  match src with
  | [] | [_] | [_, _] | [_, _, _] => contradiction
  | _ :: _ :: _ :: _ :: _ => simp [echoWord]

theorem boundary_step {src : Source} {pos : Nat} (h : pos < src.length) :
    boundary (src.drop pos) = (space src[pos] || src[pos] == 43 || src[pos] == 42 ||
      src[pos] == 59 || (closing (src.drop pos)).isSome) := by
  rw [List.drop_eq_getElem_cons h]
  rfl

end Spec.PHP.Initial
