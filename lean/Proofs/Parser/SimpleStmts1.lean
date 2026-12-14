import Proofs.Parser.Gather3
import Proofs.Parser.SimpleStmt
import Proofs.Parser.ListStatement
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def singlePeg : Spec.Peg Spec.Rule := .seq [.ref .simple_stmt, .notAhead (.tok .Semi), .tok .Newline]

def gatherPeg : Spec.Peg Spec.Rule :=
  .seq [.gather (.tok .Semi) (.ref .simple_stmt), .opt (.tok .Semi), .tok .Newline]

theorem simple_stmts_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) :
    (∀ a j, (Spec.grammar st).action src toks .simple_stmts p q (.alt 0 (.seq [.val (.node a), .empty, .tok j])) =
      .nodes [a]) ∧
    (∀ items o j, (Spec.grammar st).action src toks .simple_stmts p q
      (.alt 1 (.seq [.list items, .opt o, .tok j])) = .nodes (Spec.nodesOf items)) := by
  refine ⟨fun a j => ?_, fun items o j => ?_⟩
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.simpleStmtsAction]
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.simpleStmtsAction]

theorem sq_single_tail (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat)
    (t : Spec.PTree Spec.Value) (q : Nat) :
    SQ st src toks n [.notAhead (.tok .Semi), .tok .Newline] ([] ++ [t]) q =
      if Spec.kindAt toks q = some .Semi then some .fail
      else if Spec.kindAt toks q = some .Newline then some (.ok (.seq [t, .empty, .tok q]) (q + 1))
      else some .fail := by
  by_cases h1 : Spec.kindAt toks q = some .Semi
  · simp [SQ, Spec.execSeq, Spec.exec, Spec.notAheadRes, h1, Spec.Peg.isCut]
  · by_cases h2 : Spec.kindAt toks q = some .Newline
    · simp [SQ, Spec.execSeq, Spec.exec, Spec.notAheadRes, h2, Spec.Peg.isCut]
    · simp [SQ, Spec.execSeq, Spec.exec, Spec.notAheadRes, h1, h2, Spec.Peg.isCut]

theorem exit_refV_err (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) {N : Spec.Rule}
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    {Q : Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop} {L : Prop} {e : error.ParseError}
    {Q2 : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (h : Agree (fun n => Spec.run (Spec.grammar st) src toks n [] p N) f Q2 L (.Err e)) :
    AgreeV (fun n => SQ st src toks n (.ref N :: rest) acc p) f Q L (.Err e) := by
  simp only [SQ_ref]
  cases e with
  | InvalidSyntax _ => exact eventually_bind h (eventually_const (fun n => rfl))
  | TooDeep _ => simp only [AgreeV, Agree] at h ⊢; simp [h]
  | TooLarge => exact h

theorem exit_refV_none (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) {N : Spec.Rule}
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    {Q : Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop} {L : Prop}
    {Q2 : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (h : Agree (fun n => Spec.run (Spec.grammar st) src toks n [] p N) f Q2 L (.Ok none)) :
    AgreeV (fun n => SQ st src toks n (.ref N :: rest) acc p) f Q L (.Ok none) := by
  simp only [SQ_ref]
  exact eventually_bind h (eventually_const (fun n => rfl))

theorem simple_stmts_single_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit .simple_stmt seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hS : RuleSpec st toks src .simple_stmt statement.parse_simple_stmt y) :
    AltSpecV st toks src seeds pos statement.simple_stmts_single y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n singlePeg) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .simple_stmts pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold statement.simple_stmts_single
  step with hS seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ .simple_stmt _ _ hf _ g6) (Q := fun _ _ => True)
    (fun _ _ _ => trivial)
  have ht1 := g1.1
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      exact exit_refV_err st _ _ _ _ _ _ hAA
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, exit_refV_none st _ _ _ _ _ _ hAA⟩
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      obtain ⟨g31, g32, g33⟩ := g3
      step with at_kind_spec s1 first.«end» .Semi
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        have hk' := kindAt_of_at toks s1 first.«end».val .Semi ht1 hlt hkk
        step*
        subst_vars
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lift_ref_ev st _ _ _ _ _ _ _ _ hev
          (eventually_const (fun n => by rw [sq_single_tail]; simp [hk']))⟩
      · rename_i hb
        have hk1 := kindAt_of_not_at toks s1 first.«end».val .Semi ht1 (fun h => hb (hbb.mpr h))
        step with at_kind_spec s1 first.«end» .Newline
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb2, hbb2⟩
        split
        · rename_i hb2
          obtain ⟨hlt2, hkk2⟩ := hbb2.mp hb2
          have hk2 := kindAt_of_at toks s1 first.«end».val .Newline ht1 hlt2 hkk2
          have hnx := next_lt_at he ht1 hlt2 hkk2 (by simp)
          step with singleton_seq_content first.value as ⟨v, hv⟩
          step as ⟨i, hi⟩
          step*
          subst_vars
          refine ⟨g1, g2, ⟨by scalar_tac, by scalar_tac, Or.inr (by simp [hv]), ?_⟩,
            ⟨by scalar_tac, by scalar_tac, ?_⟩, ⟨g5, g7⟩, .seq [.val (.node av), .empty, .tok first.«end».val],
            lift_ref_ev st _ _ _ _ _ _ _ _ hev
              (eventually_const (fun n => by rw [sq_single_tail]; simp [hk2, hi])),
            [av], (simple_stmts_actions st _ pos.val _).1 _ _, ?_⟩
          · intro id hid
            simp only [hv, List.mem_singleton] at hid
            subst hid
            exact g33
          · have : i.val - 1 = first.«end».val := by scalar_tac
            simp only [this, hkk2]
            simp
          · simp only [hv]
            exact MeansAll.single hmv
        · rename_i hb2
          have hk2 := kindAt_of_not_at toks s1 first.«end».val .Newline ht1 (fun h => hb2 (hbb2.mpr h))
          step*
          subst_vars
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lift_ref_ev st _ _ _ _ _ _ _ _ hev
            (eventually_const (fun n => by rw [sq_single_tail]; simp [hk1, hk2]))⟩

end seedbed_python.parser
