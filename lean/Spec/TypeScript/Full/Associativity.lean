import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CommaEval
import Spec.TypeScript.Full.ConditionalEval

namespace Spec.TypeScript.Full

open Initial

inductive AssignmentPrefix where
  | assign (left operator : Node)
  | ternary (test : Node) (question : Span) (yes : Node) (colon : Span)

def AssignmentPrefix.build (ctx : Context) : AssignmentPrefix → Node → Node
  | .assign left op => Node.binaryWithToken ctx left op
  | .ternary test question yes colon => Node.conditional ctx test question yes colon

inductive AssignmentChain (src : Read.Input) (ctx : Context) (stop : Nat) :
    Nat → Nat → List AssignmentPrefix → Node → Prop where
  | yielded {d pos inner} {value : Node} :
      Read.run grammar src d .yield_expression ctx pos = .hit value stop inner →
      AssignmentChain src ctx stop (d + 1) pos [] value
  | arrow {d pos inner} {value : Node} :
      Read.run grammar src d .yield_expression ctx pos = .fail .miss →
      Read.run grammar src d .arrow_function ctx pos = .hit value stop inner →
      AssignmentChain src ctx stop (d + 1) pos [] value
  | last {d pos first} {value : Node} :
      Read.run grammar src (d + 1) .yield_expression ctx pos = .fail .miss →
      Read.run grammar src (d + 1) .arrow_function ctx pos = .fail .miss →
      Read.run grammar src d .logical_or ctx pos = .hit value stop first →
      Doc.eval src.entry src.bytes (Read.run grammar src d) ctx stop (tok (r := .conditional_expression) .question) = .fail .miss →
      (value.kind.isLeftHandSide = false ∨ Read.run grammar src (d + 1) .assignment_operator ctx stop = .fail .miss) →
      AssignmentChain src ctx stop (d + 2) pos [] value
  | assign {d pos q p first middle op parts last} {head : Node} :
      Read.run grammar src d .yield_expression ctx pos = .fail .miss →
      Read.run grammar src d .arrow_function ctx pos = .fail .miss →
      Read.run grammar src d .conditional_expression ctx pos = .hit head q first →
      head.kind.isLeftHandSide = true →
      Read.run grammar src d .assignment_operator ctx q = .hit op p middle →
      AssignmentChain src ctx stop d p parts last →
      AssignmentChain src ctx stop (d + 1) pos (.assign head op :: parts) last
  | ternary {d pos p q j k t1 t2 t3 t4 head question yes colon parts last} :
      Read.run grammar src (d + 1) .yield_expression ctx pos = .fail .miss →
      Read.run grammar src (d + 1) .arrow_function ctx pos = .fail .miss →
      Read.run grammar src d .logical_or ctx pos = .hit head p t1 →
      Doc.eval src.entry src.bytes (Read.run grammar src d) ctx p (tok (r := .conditional_expression) .question) = .hit question q t2 →
      Read.run grammar src d .assignment_expression (ctx.enter .conditionalTrue) q = .hit yes j t3 →
      Doc.eval src.entry src.bytes (Read.run grammar src d) ctx j (tok (r := .conditional_expression) .colon) = .hit colon k t4 →
      AssignmentChain src ctx stop d k parts last →
      AssignmentChain src ctx stop (d + 2) pos (.ternary head question.span yes colon.span :: parts) last

theorem assignment_foldr {src : Read.Input} {ctx : Context} {pos stop d : Nat} {tr : Derivation} {value : Node}
    (hit : Read.run grammar src d .assignment_expression ctx pos = .hit value stop tr) :
    ∃ parts last, AssignmentChain src ctx stop d pos parts last ∧
      value = parts.foldr (AssignmentPrefix.build ctx) last := by
  induction d using Nat.strongRecOn generalizing pos tr value with
  | ind d ih =>
    cases d with
    | zero => cases hit
    | succ d =>
      rcases assignment_hit hit with ⟨_, hy, _⟩ | ⟨miss, rest⟩
      · exact ⟨[], value, .yielded hy, rfl⟩
      rcases rest with ⟨_, ha, _⟩ | ⟨noArrow, fallback⟩
      · exact ⟨[], value, .arrow miss ha, rfl⟩
      rcases assignmentFallback_hit fallback with ⟨_, hc, endOp⟩ |
        ⟨head, op, right, _, _, _, _, _, hh, ok, ho, hr, rfl⟩
      · cases d with
        | zero => cases hc
        | succ d =>
          rcases conditional_hit hc with ⟨_, base, endQuestion⟩ |
            ⟨head, question, yes, colon, no, _, _, _, _, _, _, _, _, _, hh, hq, hy, hcolon, hn, rfl⟩
          · exact ⟨[], value, .last miss noArrow base endQuestion endOp, rfl⟩
          · obtain ⟨parts, last, chain, rfl⟩ := ih d (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) hn
            exact ⟨_, last, .ternary miss noArrow hh hq hy hcolon chain, rfl⟩
      · obtain ⟨parts, last, chain, rfl⟩ := ih d (Nat.lt_succ_self _) hr
        exact ⟨_, last, .assign miss noArrow hh ok ho chain, rfl⟩

variable {src : Read.Input} {ctx : Context} {pos stop d : Nat}

private theorem CommaItems.nested {items} (steps : CommaItems src d ctx pos items stop) :
    ∀ pair ∈ items, ∃ q parts last, AssignmentChain src ctx q d pair.1.span.stop parts last ∧
      pair.2 = parts.foldr (AssignmentPrefix.build ctx) last := by
  induction steps with
  | stop => simp
  | next _ _ hit _ _ ih =>
    intro pair mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_, assignment_foldr hit⟩
    · exact ih pair rest

theorem expression_associativity {tr : Derivation} {value : Node}
    (hit : Read.run grammar src (d + 1) .expression ctx pos = .hit value stop tr) :
    let c := ctx.enter .expression
    ∃ firstStop parts last items,
      AssignmentChain src c firstStop d pos parts last ∧ CommaItems src d c firstStop items stop ∧
      (∀ pair ∈ items, ∃ q ys y, AssignmentChain src c q d pair.1.span.stop ys y ∧
        pair.2 = ys.foldr (AssignmentPrefix.build c) y) ∧
      value = items.foldl (fun left pair => Node.binary c left .comma pair.1.span pair.2)
        (parts.foldr (AssignmentPrefix.build c) last) := by
  obtain ⟨head, q, _, items, first, steps, rfl⟩ := expression_hit hit
  obtain ⟨parts, last, chain, rfl⟩ := assignment_foldr first
  exact ⟨q, parts, last, items, chain, steps, steps.nested, rfl⟩

end Spec.TypeScript.Full
