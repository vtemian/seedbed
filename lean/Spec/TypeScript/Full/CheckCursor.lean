import Spec.TypeScript.Full.CheckIndexed

namespace Spec.TypeScript.Full.CheckCursor

abbrev Edges := List (String × Node)

structure Frame where
  parent : Node
  role : String
  rest : Edges

inductive Task where
  | enter (node : Node)
  | next (parent : Node) (rest : Edges)

def path (frames : List Frame) : List Ancestor :=
  frames.map fun f => ⟨f.parent, f.role⟩

def waiting (parent : Node) (ancestors : List Ancestor) (xs : Edges) : List Visit :=
  xs.map fun x => ⟨x.2, ⟨parent, x.1⟩ :: ancestors⟩

def siblings : List Frame → List Visit
  | [] => []
  | f :: stack => waiting f.parent (path stack) f.rest ++ siblings stack

def work (stack : List Frame) : Task → List Visit
  | .enter n => ⟨n, path stack⟩ :: siblings stack
  | .next parent xs => waiting parent (path stack) xs ++ siblings stack

def phase : Task → Nat
  | .enter _ => 0
  | .next .. => 2

def cost (stack : List Frame) (task : Task) : Nat :=
  3 * Visit.pending (work stack task) + stack.length + phase task

theorem descend (stack : List Frame) (parent child : Node) (role : String) (xs : Edges) :
    work stack (.next parent ((role, child) :: xs)) =
      work (⟨parent, role, xs⟩ :: stack) (.enter child) := rfl

theorem ascend (stack : List Frame) (f : Frame) (parent : Node) :
    work (f :: stack) (.next parent []) = work stack (.next f.parent f.rest) := rfl

theorem expansion (stack : List Frame) (node : Node) :
    work stack (.next node node.childRoles) =
      Visit.pushChildren ⟨node, path stack⟩ (siblings stack) := rfl

theorem enter_lt (stack : List Frame) (n : Node) :
    cost stack (.next n n.childRoles) < cost stack (.enter n) := by
  rw [cost, cost, expansion, work, Visit.pending_step, phase, phase]
  grind

theorem descend_lt (stack : List Frame) (parent child : Node) (role : String) (xs : Edges) :
    cost (⟨parent, role, xs⟩ :: stack) (.enter child) <
      cost stack (.next parent ((role, child) :: xs)) := by
  rw [cost, cost, descend, List.length_cons, phase, phase]
  grind

theorem ascend_lt (stack : List Frame) (f : Frame) (parent : Node) :
    cost stack (.next f.parent f.rest) < cost (f :: stack) (.next parent []) := by
  rw [cost, cost, ascend, List.length_cons, phase, phase]
  grind

def run (step : Best → Visit → Best) (stack : List Frame) (task : Task) (best : Best) : Best :=
  match task with
  | .enter n => run step stack (.next n n.childRoles) (step best ⟨n, path stack⟩)
  | .next parent ((role, child) :: rest) =>
    run step (⟨parent, role, rest⟩ :: stack) (.enter child) best
  | .next _ [] =>
    match stack with
    | [] => best
    | f :: stack => run step stack (.next f.parent f.rest) best
termination_by cost stack task
decreasing_by
  · exact enter_lt _ _
  · exact descend_lt _ _ _ _ _
  · exact ascend_lt _ _ _

theorem run_eq (step : Best → Visit → Best) (stack : List Frame) (task : Task) (best : Best) :
    run step stack task best = Visit.reduce step best (work stack task) := by
  cases task with
  | enter n =>
    rw [run, run_eq step stack (.next n n.childRoles) _, expansion, work,
      Visit.reduce step best (⟨n, path stack⟩ :: siblings stack)]
  | next parent rest =>
    cases rest with
    | nil =>
      cases stack with
      | nil =>
        rw [run]
        change best = Visit.reduce step best []
        rw [Visit.reduce]
      | cons f stack =>
        rw [run, run_eq step stack (.next f.parent f.rest) best, ascend]
    | cons edge xs =>
      obtain ⟨role, child⟩ := edge
      rw [run, run_eq step (⟨parent, role, xs⟩ :: stack) (.enter child) best, descend]
termination_by cost stack task
decreasing_by
  · exact enter_lt _ _
  · exact ascend_lt _ _ _
  · exact descend_lt _ _ _ _ _

theorem check (active : CheckMask) (env : CheckEnv) (root : Node) :
    run (visitBest (rankedChecks active) env) [] (.enter root) none =
      checkActive active env root := by
  rw [run_eq]
  rfl

end Spec.TypeScript.Full.CheckCursor
