import Spec.TypeScript.Lexical.WordKey

namespace Spec.TypeScript

structure NameInfo where
  key : Nat
  fixed : Bool
  braced : Bool
  deriving DecidableEq, Repr

def NameInfo.start : NameInfo := ⟨1, false, false⟩

def NameInfo.add (acc : NameInfo) (u : IdentifierUnit) : NameInfo :=
  ⟨wordStep acc.key u.value, acc.fixed || u.escape == some .fixed,
    acc.braced || u.escape == some .braced⟩

def IdentifierName.info (n : IdentifierName) : NameInfo := ⟨wordKey n.value, n.fixed, n.braced⟩

theorem NameInfo.fold (us : List IdentifierUnit) (acc : NameInfo) :
    us.foldl add acc = ⟨(us.map IdentifierUnit.value).foldl wordStep acc.key,
      acc.fixed || us.any (fun u => u.escape == some .fixed),
      acc.braced || us.any (fun u => u.escape == some .braced)⟩ := by
  induction us generalizing acc with
  | nil => simp
  | cons u us ih => simp only [List.foldl_cons, ih, add, List.map_cons, List.any_cons, Bool.or_assoc]

theorem IdentifierName.fold_info (n : IdentifierName) :
    n.units.foldl NameInfo.add .start = n.info := by
  simp [NameInfo.fold, NameInfo.start, info, wordKey, value, fixed, braced]

theorem IdentifierName.lookup_info (n : IdentifierName) :
    lookupWordKey n.info.key = lookupWord n.value := lookupWordKey_eq _

theorem IdentifierName.private_info (n : IdentifierName) (pos start : Nat) :
    (n.prepend pos ⟨35, start, none⟩).info = { n.info with key := 0 } := by
  have hh : wordStep 1 35 = 0 := by decide
  simp [prepend, info, wordKey, value, fixed, braced, hh, wordFold_zero]

end Spec.TypeScript
