import Spec.TypeScript.Full.CheckNameChain

namespace Spec.TypeScript.Full.Decorators

def forbidden (k : Kind) : Bool :=
  ![Kind.decorator, .exportKeyword, .defaultKeyword].contains k

def restricted (k : Kind) : Bool := k == .abstractKeyword || k == .declareKeyword

structure Prefix where
  illegal : Bool
  exported : Bool
  first : Option Bool

structure State where
  prior : Prefix
  closed : Bool
  later : Bool
  restricted : Bool

structure Summary where
  prior : Prefix
  later : Bool
  restricted : Bool

def empty : State := ⟨⟨false, false, none⟩, false, false, false⟩

def add (st : Prefix) (k : Kind) : Prefix :=
  ⟨st.illegal || forbidden k, st.exported || k == .exportKeyword,
    st.first.orElse fun _ => some (k == .decorator)⟩

def advance (pos : Nat) (st : State) (n : Node) : State :=
  let closed := st.closed || pos ≤ n.span.start
  ⟨if closed then st.prior else add st.prior n.kind,
    closed, st.later || (n.kind == .defaultKeyword && pos < n.span.start),
    st.restricted || restricted n.kind⟩

def summarize (pos : Nat) (st : State) (xs : List Node) : Summary :=
  let prior := if st.closed then [] else xs.takeWhile (·.span.start < pos)
  ⟨⟨st.prior.illegal || prior.any (fun m => forbidden m.kind),
    st.prior.exported || prior.any (·.kind == .exportKeyword),
    st.prior.first.orElse fun _ => prior.head?.map (·.kind == .decorator)⟩,
    st.later || xs.any (fun m => m.kind == .defaultKeyword && pos < m.span.start),
    st.restricted || xs.any (fun m => restricted m.kind)⟩

def done (st : State) : Summary := ⟨st.prior, st.later, st.restricted⟩

theorem nil (pos : Nat) (st : State) : summarize pos st [] = done st := by
  obtain ⟨⟨bad, exported, first⟩, closed, later, blocked⟩ := st
  cases first <;> simp [summarize, done, Option.orElse]

theorem cons (pos : Nat) (st : State) (n : Node) (xs : List Node) :
    summarize pos st (n :: xs) = summarize pos (advance pos st n) xs := by
  cases h : st.closed <;> by_cases lt : n.span.start < pos
  all_goals
    simp [summarize, add, advance, h, lt, Nat.not_le.mpr,
      Nat.not_lt.mp, Bool.or_assoc]
  all_goals cases hp : st.prior.first <;> rfl

theorem property (pos : Nat) (n : Node) :
    (summarize pos empty (n.childrenAt "modifiers")).restricted =
      (n.hasModifier .abstractKeyword || n.hasModifier .declareKeyword) := by
  simp only [summarize, empty, Bool.false_or, Node.hasModifier]
  induction n.childrenAt "modifiers" with
  | nil => rfl
  | cons m xs ih =>
    rw [List.any_cons, ih, List.any_cons, List.any_cons, restricted]
    ac_rfl

end Spec.TypeScript.Full.Decorators
