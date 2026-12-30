import Proofs.TypeScript.Parser.FullCheckWalk
import Spec.TypeScript.Full.CheckActiveFile
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_stack

open Spec.TypeScript

variable {ops : Operations} {p : Projection} {loop : Loop} {limit : Usize}
  {keep : alloc.vec.Vec Siblings → Prop} {active : Full.CheckMask} {env : Full.CheckEnv} {n : Full.Node}

def start (loop : Loop) : Result Reply :=
  loop (.Enter .Source) ⟨alloc.vec.Vec.new Frame, 0#usize⟩ ⟨none, alloc.vec.Vec.new Siblings⟩

theorem walk_for_spec {keys : Keys} {step : Full.Best → Full.Visit → Full.Best}
    (unroll : Unroll ops limit loop) (sound : Sound ops p step keep keys)
    (fresh : keep (alloc.vec.Vec.new Siblings)) (root : p.node .Source n) :
    start loop ⦃ r => PostFor keys limit.val (n.visits [])
      (Full.CheckCursor.run step [] (.enter n) none) r ⦄ := by
  have runs := sound.iterate (b := ⟨none, alloc.vec.Vec.new Siblings⟩) unroll _
    (Nat.lt_succ_self _) (.enter root) (Stack.empty_bounded _) .nil .none fresh
  change start loop ⦃ r =>
    PostFor keys limit.val (Full.Visit.walk [⟨n, []⟩])
      (Full.CheckCursor.run step [] (.enter n) none) r ⦄ at runs
  rw [Full.Visit.walk_singleton] at runs
  exact runs

theorem walk_spec (unroll : Unroll ops limit loop)
    (sound : Sound ops p (Full.visitBest (Full.rankedChecks active) env) keep)
    (fresh : keep (alloc.vec.Vec.new Siblings)) (root : p.node .Source n) :
    start loop ⦃ r => Post limit.val (n.visits []) (Full.checkActive active env n) r ⦄ := by
  rw [← Full.CheckCursor.check]
  exact walk_for_spec unroll sound fresh root

theorem PostFor.bounded {keys : Keys} {answer : Full.Best} {r : Reply} {vs : List Full.Visit}
    {bound : Nat} (post : PostFor keys bound vs answer r) :
    (∃ x, r = .Ok x ∧ WinnerFor keys x answer) ↔ ∀ v ∈ vs, v.path.length ≤ bound := by
  rcases r with got | ⟨⟩
  · exact ⟨fun _ => post.2, fun _ => ⟨got, rfl, post.1⟩⟩
  · obtain ⟨v, hv, tooDeep⟩ := post
    exact ⟨by simp, fun fit => False.elim (Nat.not_lt_of_le (fit v hv) tooDeep)⟩

theorem Post.bounded {answer : Full.Best} {r : Reply} {vs : List Full.Visit} {bound : Nat}
    (post : Post bound vs answer r) :
    (∃ x, r = .Ok x ∧ Winner x answer) ↔ ∀ v ∈ vs, v.path.length ≤ bound :=
  PostFor.bounded post

variable {src : Source} {kind : FileKind} {f : Full.SourceFile src kind}

def CheckedPost (limit : Nat) (file : Full.SourceFile src kind)
    (answer : Except Full.CheckedError (Full.SourceFile src kind)) : Reply → Prop
  | .Ok none => answer = .ok file
  | .Ok (some x) => ∃ i, x.Rel i ∧ answer = .error (.inr i)
  | .Err .Capacity => ∃ v ∈ file.tree.visits [], limit < v.path.length

theorem active_spec (unroll : Unroll ops limit loop)
    (sound : Sound ops p (Full.visitBest (Full.rankedChecks active) f.env) keep)
    (fresh : keep (alloc.vec.Vec.new Siblings))
    (parsed : Full.parseFile src kind = .ok f) (root : p.node .Source f.tree) :
    start loop ⦃ r => CheckedPost limit.val f (Full.parseCheckedActive active src kind) r ⦄ := by
  apply WP.spec_mono (walk_spec unroll sound fresh root)
  intro r post
  simp only [Full.parseCheckedActive, parsed]
  rcases r with x | ⟨⟩
  · obtain ⟨winner, _⟩ := post
    cases check : Full.checkActive active f.env f.tree with
    | none =>
      rw [check] at winner
      cases winner
      rfl
    | some i =>
      rw [check] at winner
      cases winner with
      | some rel => exact ⟨i, rel, rfl⟩
  · exact post

theorem complete_spec (unroll : Unroll ops limit loop)
    (sound : Sound ops p (Full.visitBest Full.syntaxChecks.zipIdx f.env) keep)
    (fresh : keep (alloc.vec.Vec.new Siblings))
    (parsed : Full.parseFile src kind = .ok f) (root : p.node .Source f.tree) :
    start loop ⦃ r => CheckedPost limit.val f (Full.parseChecked src kind) r ⦄ := by
  rw [← Full.parseCheckedActive_all]
  apply active_spec unroll _ fresh parsed root
  rw [Full.rankedChecks_all]
  exact sound

end seedbed_typescript.parser.full.check_stack
