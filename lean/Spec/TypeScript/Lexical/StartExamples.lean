import Spec.TypeScript.Lexical.Start

namespace Spec.TypeScript

example : sourceStart [35, 33] 0 = .ok (some ⟨.hashbang, ⟨0, 2⟩⟩) :=
  by with_unfolding_all rfl

example : sourceStart [35, 33, 47, 0, 120] 0 = .ok (some ⟨.hashbang, ⟨0, 5⟩⟩) :=
  by with_unfolding_all rfl

example : lineTerminators.length = 5 ∧ lineTerminators.all (fun (_, ending) =>
    match sourceStart ([35, 33, 0, 0xC2, 0x85, 120] ++ ending ++ [121]) 0 with
    | .ok (some ⟨.hashbang, ⟨0, 6⟩⟩) => true
    | _ => false) = true := by decide +kernel

private def bom : Source := [0xEF, 0xBB, 0xBF]

example : sourceStart (bom ++ bom ++ [0xC2, 0x85, 9, 32, 13, 10]) 0 =
    .ok (some ⟨.space, ⟨0, 10⟩⟩) := by with_unfolding_all rfl
example : sourceStart (bom ++ [35, 33]) 0 =
    .ok (some ⟨.space, ⟨0, 3⟩⟩) := by with_unfolding_all rfl
example : sourceStart (bom ++ [35, 33]) 3 =
    .error ⟨.misplacedHashbang, 3⟩ := by with_unfolding_all rfl
example : sourceStart [10, 35, 33, 120] 1 =
    .error ⟨.misplacedHashbang, 1⟩ := by with_unfolding_all rfl

example : [[], [35], [35, 32, 33], [33], [0xEF], [0xEF, 0xBB], [32, 35, 33]].all (fun src =>
    match sourceStart src 0 with
    | .ok none => true
    | _ => false) = true := by decide +kernel

example : sourceStart (120 :: bom) 1 = .ok none := by with_unfolding_all rfl
example : sourceStart [35, 33] 2 = .ok none := by with_unfolding_all rfl

end Spec.TypeScript
