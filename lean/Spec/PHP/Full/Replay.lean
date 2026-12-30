import Spec.PHP.Full.Grammar

namespace Spec.PHP.Full

inductive Action where
  | shift (t : Terminal)
  | reduce (rule : Nat)
  deriving DecidableEq, Repr

def Action.terminal : Action → Option Terminal
  | .shift t => some t
  | .reduce _ => none

def Tree.post : Tree → List Action
  | .leaf t => [.shift t]
  | .node n ts => ts.flatMap Tree.post ++ [.reduce n]
termination_by t => sizeOf t

abbrev Frame := Nat × Tree

def perform (g : Grammar) (stack : List Frame) : Action → Option (List Frame)
  | .shift t =>
    if t.symbol < firstNonterminal then some ((t.symbol, .leaf t) :: stack) else none
  | .reduce n => do
    let p ← g.rule n
    let front := (stack.take p.rhs.length).reverse
    if front.map Prod.fst = p.rhs then
      return (p.lhs, .node n (front.map Prod.snd)) :: stack.drop p.rhs.length
    else none

def replay (g : Grammar) (stack : List Frame) : List Action → Option (List Frame)
  | [] => some stack
  | a :: rest => (perform g stack a).bind fun next => replay g next rest

def decode (g : Grammar) (actions : List Action) : Option Frame :=
  match replay g [] actions with
  | some [f] => some f
  | _ => none

variable {g : Grammar}

def stackPost (stack : List Frame) := (stack.reverse.map Prod.snd).flatMap Tree.post

def Valid (g : Grammar) (stack : List Frame) :=
  ∀ f ∈ stack, Derives g f.1 f.2 (f.2.post.filterMap Action.terminal)

theorem Valid.forest {stack : List Frame} (v : Valid g stack) :
    Forest g (stack.map Prod.fst) (stack.map Prod.snd)
      (((stack.map Prod.snd).flatMap Tree.post).filterMap Action.terminal) := by
  induction stack with
  | nil => exact .nil
  | cons f stack ih =>
    simp only [List.map_cons, List.flatMap_cons, List.filterMap_append]
    exact .cons (v f (.head _)) (ih fun t h => v t (.tail _ h))

theorem perform_sound {stack next : List Frame} {a : Action} (v : Valid g stack)
    (h : perform g stack a = some next) :
    Valid g next ∧ stackPost next = stackPost stack ++ [a] := by
  cases a with
  | shift t =>
    rw [perform] at h
    split at h
    next ok =>
      cases h
      constructor
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hs
        · simpa [Tree.post, Action.terminal] using Derives.leaf (g := g) t ok
        · exact v f hs
      · simp [stackPost, Tree.post]
    next => contradiction
  | reduce n =>
    cases rule : g.rule n with
    | none => simp [perform, rule] at h
    | some p =>
      let front := (stack.take p.rhs.length).reverse
      let rest := stack.drop p.rhs.length
      have parts : front.reverse ++ rest = stack := by simp [front, rest]
      have children : Valid g front := by
        intro f hf
        apply v
        rw [← parts]
        simp [hf]
      simp only [perform, rule, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      next eq =>
        change front.map Prod.fst = p.rhs at eq
        cases h
        constructor
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hs
          · have forest := children.forest
            rw [eq] at forest
            change Derives g p.lhs (.node n (front.map Prod.snd))
              ((Tree.node n (front.map Prod.snd)).post.filterMap Action.terminal)
            rw [Tree.post, List.filterMap_append,
              show [Action.reduce n].filterMap Action.terminal = [] by rfl, List.append_nil]
            exact Derives.node rule forest
          · apply v
            rw [← parts]
            exact List.mem_append_right _ hs
        · change stackPost ((p.lhs, .node n (front.map Prod.snd)) :: rest) = _
          rw [← parts]
          simp [stackPost, Tree.post]
      next => contradiction

theorem replay_sound {stack final : List Frame} {actions : List Action} (v : Valid g stack)
    (ok : replay g stack actions = some final) :
    Valid g final ∧ stackPost final = stackPost stack ++ actions := by
  induction actions generalizing stack with
  | nil =>
    cases ok
    exact ⟨v, by simp⟩
  | cons a rest ih =>
    rw [replay] at ok
    obtain ⟨next, hs, hr⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨vn, he⟩ := perform_sound v hs
    obtain ⟨vf, hf⟩ := ih vn hr
    exact ⟨vf, by simp [hf, he]⟩

mutual
  theorem Derives.replay {s : Nat} {t : Tree} {input : List Terminal} (d : Derives g s t input)
      (stack : List Frame) (more : List Action) :
      Full.replay g stack (t.post ++ more) = Full.replay g ((s, t) :: stack) more ∧
      t.post.filterMap Action.terminal = input := by
    cases d with
    | leaf t h => simp [Tree.post, Full.replay, perform, h, Action.terminal]
    | @node n p ts input rule forest =>
      obtain ⟨run, tokens⟩ := forest.replay stack (.reduce n :: more)
      have size : (p.rhs.zip ts).reverse.length = p.rhs.length := by simp [forest.arity]
      have fst : (p.rhs.zip ts).map Prod.fst = p.rhs := List.map_fst_zip (by simp [forest.arity])
      have snd : (p.rhs.zip ts).map Prod.snd = ts := List.map_snd_zip (by simp [forest.arity])
      rw [Tree.post, List.append_assoc, List.singleton_append, run]
      constructor
      · rw [Full.replay]
        simp only [perform, rule, Option.bind_eq_bind, Option.bind_some, List.take_left' size,
          List.reverse_reverse, fst, ite_true, snd, List.drop_left' size]
        rfl
      · simp [List.filterMap_append, tokens, Action.terminal]
  termination_by sizeOf t

  theorem Forest.replay {xs : List Nat} {ts : List Tree} {input : List Terminal}
      (d : Forest g xs ts input) (stack : List Frame) (more : List Action) :
      Full.replay g stack (ts.flatMap Tree.post ++ more) =
        Full.replay g ((xs.zip ts).reverse ++ stack) more ∧
      (ts.flatMap Tree.post).filterMap Action.terminal = input := by
    cases d with
    | nil => exact ⟨rfl, rfl⟩
    | @cons x xs t ts a b head tail =>
      obtain ⟨first, ha⟩ := head.replay stack (ts.flatMap Tree.post ++ more)
      obtain ⟨rest, hb⟩ := tail.replay ((x, t) :: stack) more
      rw [List.flatMap_cons, List.append_assoc, first, rest]
      simp [List.filterMap_append, ha, hb]
  termination_by sizeOf ts
end

theorem decode_iff {actions : List Action} {s : Nat} {t : Tree} :
    decode g actions = some (s, t) ↔
      Derives g s t (actions.filterMap Action.terminal) ∧ actions = t.post := by
  constructor
  · intro h
    unfold decode at h
    split at h
    next hit =>
      cases h
      obtain ⟨vf, hf⟩ := replay_sound (fun _ h => by contradiction) hit
      have he : actions = t.post := by simpa [stackPost] using hf.symm
      rw [he]
      exact ⟨vf (s, t) (.head _), rfl⟩
    next => contradiction
  · rintro ⟨d, rfl⟩
    have h := (d.replay [] []).1
    rw [List.append_nil, replay] at h
    simp [decode, h]

theorem derives_iff {input : List Terminal} {s : Nat} {t : Tree} :
    Derives g s t input ↔ decode g t.post = some (s, t) ∧
      t.post.filterMap Action.terminal = input := by
  constructor
  · intro d
    have yield := (d.replay [] []).2
    exact ⟨decode_iff.mpr ⟨yield.symm ▸ d, rfl⟩, yield⟩
  · rintro ⟨ok, rfl⟩
    exact (decode_iff.mp ok).1

theorem Derives.unique {a b : Nat} {t : Tree} {xs ys : List Terminal}
    (ha : Derives g a t xs) (hb : Derives g b t ys) : a = b ∧ xs = ys := by
  obtain ⟨left, hx⟩ := derives_iff.mp ha
  obtain ⟨right, hy⟩ := derives_iff.mp hb
  exact ⟨congrArg Prod.fst (Option.some.inj (left.symm.trans right)), hx.symm.trans hy⟩

end Spec.PHP.Full
