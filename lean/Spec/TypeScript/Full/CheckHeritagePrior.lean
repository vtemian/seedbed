import Spec.TypeScript.Full.CheckNameChain

namespace Spec.TypeScript.Full.Heritage

def keyword (n : Node) : Option Bool := (clauseKeyword n).map (· == .kwExtends)

theorem keyword_iff (n : Node) (k : TokenKind) (hk : k ∈ [TokenKind.kwExtends, .kwImplements]) :
    (keyword n == some (k == .kwExtends)) = (clauseKeyword n == some k) := by
  obtain ⟨s, kind, fs, flags⟩ := n
  cases kind <;> try rfl
  cases fs with
  | token t ht tail =>
    have p : t = .kwExtends ∨ t = .kwImplements := by simpa using ht
    have q : k = .kwExtends ∨ k = .kwImplements := by simpa using hk
    rcases p with rfl | rfl <;> rcases q with rfl | rfl <;> rfl

structure Prior where
  any : Bool
  repeated : Bool

def empty : Prior := ⟨false, false⟩

def add (kw : Bool) (seen : Prior) (n : Node) : Prior :=
  ⟨true, seen.repeated || keyword n == some kw⟩

def prior (pos : Nat) (kw : Bool) (seen : Prior) (xs : List Node) : Prior :=
  let preceding := xs.takeWhile (·.span.start < pos)
  ⟨seen.any || !preceding.isEmpty, seen.repeated || preceding.any (fun n => keyword n == some kw)⟩

theorem prior_nil (p : Nat) (kw : Bool) (seen : Prior) : prior p kw seen [] = seen := by
  simp [prior]

theorem prior_cons (p : Nat) (kw : Bool) (seen : Prior) (n : Node) (xs : List Node) :
    prior p kw seen (n :: xs) =
      if n.span.start < p then prior p kw (add kw seen n) xs else seen := by
  by_cases earlier : n.span.start < p <;>
    simp [prior, List.takeWhile_cons, earlier, add, Bool.or_assoc]

theorem prior_eq (p : Nat) (k : TokenKind) (hk : k ∈ [TokenKind.kwExtends, .kwImplements])
    (xs : List Node) :
    prior p (k == .kwExtends) empty xs =
      let preceding := xs.takeWhile (·.span.start < p)
      ⟨!preceding.isEmpty, preceding.any (fun n => clauseKeyword n == some k)⟩ := by
  simp only [prior, empty, Bool.false_or, keyword_iff _ _ hk]

end Spec.TypeScript.Full.Heritage
