import Proofs.TypeScript.Tree.Children
import Spec.TypeScript.Events
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.tree.walk.Walk

open children Spec.TypeScript seedbed_typescript.parser

def Fits (w : Walk) : Prop := w.live.val ≤ w.path.val.length

def frames (w : Walk) : List Children := (w.path.val.take w.live.val).reverse

theorem frames_length {w : Walk} (h : Fits w) : w.frames.length = w.live.val := by
  simp [frames, Nat.min_eq_left h]

end seedbed_typescript.tree.walk.Walk
