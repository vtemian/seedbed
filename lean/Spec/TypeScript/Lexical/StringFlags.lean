import Spec.TypeScript.Lexical.StringLiteral

namespace Spec.TypeScript

structure StringFlags where
  fixed : Bool
  braced : Bool
  hex : Bool
  deriving DecidableEq, Repr

def StringFlags.plain : StringFlags := ⟨false, false, false⟩

def StringFlags.add (acc : StringFlags) (u : StringUnit) : StringFlags :=
  ⟨acc.fixed || u.kind == .fixed, acc.braced || u.kind == .braced,
    acc.hex || u.kind == .hex⟩

def StringLiteral.flags (s : StringLiteral) : StringFlags :=
  ⟨s.characters.any (fun u => u.kind == .fixed),
    s.characters.any (fun u => u.kind == .braced),
    s.characters.any (fun u => u.kind == .hex)⟩

theorem StringFlags.fold (us : List StringUnit) (acc : StringFlags) :
    us.foldl add acc = ⟨acc.fixed || us.any (fun u => u.kind == .fixed),
      acc.braced || us.any (fun u => u.kind == .braced),
      acc.hex || us.any (fun u => u.kind == .hex)⟩ := by
  induction us generalizing acc with
  | nil => simp
  | cons u us ih => simp only [List.foldl_cons, ih, add, List.any_cons, Bool.or_assoc]

theorem StringLiteral.fold_flags (s : StringLiteral) :
    s.characters.foldl StringFlags.add .plain = s.flags := by
  simp [StringFlags.fold, StringFlags.plain, flags]

private def flagsOf (text : String) :=
  (stringLiteral (text.toList.map Char.toNat) 0).map (Option.map StringLiteral.flags)

example : flagsOf "'a\\n\\q\\\r\n'" = .ok (some .plain) := by cbv
example : flagsOf "'\\u0061b\\u{63}'" = .ok (some ⟨true, true, false⟩) := by cbv
example : flagsOf "\"\\x41\\u{42}\\x43\"" = .ok (some ⟨false, true, true⟩) := by cbv
example : flagsOf "'\\x41\\u0042\\u{43}'" = .ok (some ⟨true, true, true⟩) := by cbv

end Spec.TypeScript
