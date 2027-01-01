import Proofs.TypeScript.Parser.FullCheckBest
import Proofs.TypeScript.Parser.FullCheckStack
import Spec.TypeScript.Full.CheckCursor
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_stack

open Spec.TypeScript
open Full.CheckCursor hiding Frame Task

def initial : Cursor := ⟨0#usize, 0#usize⟩

structure Projection where
  node : Handle → Full.Node → Prop
  role : Role → String → Prop
  suffix : Handle → Cursor → Edges → Prop
  first : ∀ {h n}, node h n → suffix h initial n.childRoles

namespace Projection

inductive EdgeRel (p : Projection) (parent : Handle) : Option Edge → Edges → Prop
  | nil : EdgeRel p parent none []
  | cons {x : Edge} {n : Full.Node} {r : String} {xs : Edges}
      (node : p.node x.child n) (role : p.role x.role r) (suffix : p.suffix parent x.rest xs) :
      EdgeRel p parent (some x) ((r, n) :: xs)

inductive TaskRel (p : Projection) : Task → Full.CheckCursor.Task → Prop
  | enter {h n} (node : p.node h n) : TaskRel p (.Enter h) (.enter n)
  | next {h n c xs} (node : p.node h n) (suffix : p.suffix h c xs) :
      TaskRel p (.Next h c) (.next n xs)

structure FrameRel (p : Projection) (f : Frame) (a : Full.CheckCursor.Frame) : Prop where
  parent : p.node f.parent a.parent
  role : p.role f.role a.role
  suffix : p.suffix f.parent f.rest a.rest

inductive Aligned (p : Projection) : List Frame → List Full.CheckCursor.Frame → Prop
  | nil : Aligned p [] []
  | cons {x a xs fs} (head : p.FrameRel x a) (tail : Aligned p xs fs) :
      Aligned p (x :: xs) (a :: fs)

inductive Parent (p : Projection) : Option Frame → Option Full.Ancestor → Prop
  | none : Parent p none none
  | some {x : Frame} {n r} (parent : p.node x.parent n) (role : p.role x.role r) :
      Parent p (some x) (some ⟨n, r⟩)

def Path (p : Projection) (s : Stack) (fs : List Full.CheckCursor.Frame) : Prop :=
  ∃ xs, s.Holds xs ∧ p.Aligned xs fs

variable {p : Projection} {xs : List Frame} {fs : List Full.CheckCursor.Frame}

theorem Aligned.length (h : p.Aligned xs fs) : xs.length = fs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

theorem Aligned.get (h : p.Aligned xs fs) (i : Nat) :
    p.Parent xs[i]? (path fs)[i]? := by
  induction h generalizing i with
  | nil =>
    simp [path]
    exact .none
  | cons head _ ih =>
    cases i with
    | zero => exact .some head.parent head.role
    | succ i => simpa [path] using ih i

theorem Path.ancestor {s : Stack} (good : p.Path s fs) (i : Usize) :
    s.ancestor i ⦃ r => p.Parent r (path fs)[i.val]? ⦄ := by
  obtain ⟨xs, held, aligned⟩ := good
  apply WP.spec_mono (Stack.ancestor_spec s i held)
  rintro _ rfl
  exact aligned.get i.val

theorem Path.depth {s : Stack} (good : p.Path s fs) :
    s.depth ⦃ r => r.val = (path fs).length ⦄ := by
  obtain ⟨xs, held, aligned⟩ := good
  rw [path, List.length_map, ← aligned.length]
  exact Stack.depth_spec held

end Projection

structure Operations where
  read : Handle → Cursor → Result (Option Edge)
  evaluate : Handle → Stack → Progress → Result Progress

structure Sound (ops : Operations) (p : Projection) (step : Full.Best → Full.Visit → Full.Best)
    (keep : alloc.vec.Vec Siblings → Prop) (keys : Keys := Full.checkAlternatives) : Prop where
  next : ∀ {h n c xs}, p.node h n → p.suffix h c xs →
    ops.read h c ⦃ r => p.EdgeRel h r xs ⦄
  visit : ∀ {h n s fs b a}, p.node h n → p.Path s fs → WinnerFor keys b.best a → keep b.memo →
    ops.evaluate h s b ⦃ r => WinnerFor keys r.best (step a ⟨n, path fs⟩) ∧ keep r.memo ⦄

end seedbed_typescript.parser.full.check_stack
