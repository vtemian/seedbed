import Proofs.TypeScript.Parser.FullCheckView
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_stack

open Spec.TypeScript
open Full.CheckCursor hiding Frame Task

abbrev Reply := core.result.Result (Option Issue) Limit
abbrev Loop := Task → Stack → Progress → Result Reply

def advance (ops : Operations) (limit : Usize) (loop : Loop) (t : Task) (s : Stack)
    (progress : Progress) : Result Reply := do
  match t with
  | .Enter n =>
    let newer ← ops.evaluate n s progress
    loop (.Next n initial) s newer
  | .Next parent c =>
    let edge ← ops.read parent c
    match edge with
    | some e =>
      if s.live = limit then ok (.Err .Capacity)
      else
        let larger ← s.push ⟨parent, e.role, e.rest⟩
        loop (.Enter e.child) larger progress
    | none =>
      let (top, smaller) ← s.pop
      match top with
      | some f => loop (.Next f.parent f.rest) smaller progress
      | none => ok (.Ok progress.best)

def Unroll (ops : Operations) (limit : Usize) (loop : Loop) : Prop :=
  ∀ t s b, loop t s b = advance ops limit loop t s b

def PostFor (keys : Keys) (limit : Nat) (visits : List Full.Visit) (expected : Full.Best) : Reply → Prop
  | .Ok answer => WinnerFor keys answer expected ∧ ∀ v ∈ visits, v.path.length ≤ limit
  | .Err .Capacity => ∃ v ∈ visits, limit < v.path.length

abbrev Post := PostFor Full.checkAlternatives

variable {keys : Keys}

theorem PostFor.cons {limit : Nat} {visits : List Full.Visit} {expected : Full.Best} {r : Reply}
    (post : PostFor keys limit visits expected r) (v : Full.Visit) (small : v.path.length ≤ limit) :
    PostFor keys limit (v :: visits) expected r := by
  rcases r with r | ⟨⟩
  · refine ⟨post.1, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact small
    · exact post.2 w hw
  · obtain ⟨w, hw, large⟩ := post
    exact ⟨w, List.mem_cons_of_mem _ hw, large⟩

theorem Post.cons {limit : Nat} {visits : List Full.Visit} {expected : Full.Best} {r : Reply}
    (post : Post limit visits expected r) (v : Full.Visit) (small : v.path.length ≤ limit) :
    Post limit (v :: visits) expected r :=
  PostFor.cons post v small

variable {ops : Operations} {p : Projection} {step : Full.Best → Full.Visit → Full.Best}
  {keep : alloc.vec.Vec Siblings → Prop} {loop : Loop} {limit : Usize}

theorem Sound.iterate (sound : Sound ops p step keep keys) (unroll : Unroll ops limit loop)
    (fuel : Nat) {t : Task} {u : Full.CheckCursor.Task} {s : Stack}
    {xs : List Frame} {fs : List Full.CheckCursor.Frame} {b : Progress} {a : Full.Best}
    (size : cost fs u < fuel) (tasks : p.TaskRel t u) (space : s.Bounded xs limit)
    (aligned : p.Aligned xs fs) (best : WinnerFor keys b.best a) (kept : keep b.memo) :
    loop t s b ⦃ r => PostFor keys limit.val (Full.Visit.walk (work fs u)) (run step fs u a) r ⦄ := by
  induction fuel generalizing t u s xs fs b a with
  | zero => exact False.elim (Nat.not_lt_zero _ size)
  | succ fuel ih =>
    have room := Nat.le_of_lt_succ size
    have live := space.1.length
    have len := aligned.length
    have fit : xs.length ≤ limit.val := live.le.trans (space.1.1.trans space.2)
    rw [unroll t s b]
    cases tasks with
    | @enter h n node =>
      rw [advance]
      apply WP.spec_bind (sound.visit node ⟨xs, space.1, aligned⟩ best kept)
      rintro x ⟨got, kept⟩
      apply WP.spec_mono (ih ((enter_lt fs n).trans_le room)
        (.next node (p.first node)) space aligned got kept)
      intro r post
      rw [expansion] at post
      rw [work, Full.Visit.walk, run]
      apply PostFor.cons post
      simpa only [path, List.length_map, ← len] using fit
    | @next h n c edges node suffix =>
      rw [advance]
      apply WP.spec_bind (sound.next node suffix)
      intro reply read
      cases read with
      | nil =>
        apply WP.spec_bind (Stack.pop_bounded s space)
        rintro ⟨top, smaller⟩ ⟨eq, popped⟩
        subst top
        cases aligned with
        | nil =>
          change ok (.Ok b.best : Reply) ⦃ r => PostFor keys limit.val (Full.Visit.walk [])
            (run step [] (.next n []) a) r ⦄
          rw [WP.spec_ok, Full.Visit.walk, run]
          exact ⟨best, by simp⟩
        | @cons f frame xs fs pair rest =>
          rw [ascend, run]
          exact ih ((ascend_lt fs frame n).trans_le room)
            (.next pair.parent pair.suffix) popped rest best kept
      | @cons edge child role rest hn hr rem =>
        dsimp only
        split
        next atLimit =>
          have eq : fs.length = limit.val := len.symm.trans (live.trans (congrArg (·.val) atLimit))
          rw [WP.spec_ok, descend, work, Full.Visit.walk]
          refine ⟨_, List.Mem.head _, ?_⟩
          simp [path, eq]
        next hasSpace =>
          have lt : xs.length < limit.val := by scalar_tac
          apply WP.spec_bind (Stack.push_bounded s ⟨h, edge.role, edge.rest⟩ space lt)
          intro larger pushed
          rw [descend, run]
          exact ih ((descend_lt fs n child role rest).trans_le room)
            (.enter hn) pushed (.cons ⟨node, hr, rem⟩ aligned) best kept

end seedbed_typescript.parser.full.check_stack
