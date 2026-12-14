import Proofs.Parser.ListLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def statementsAlt : Spec.Peg Spec.Rule := .seq [.plus (.ref .statement)]

def statementsBody : ListFn := fun source state pos val => do
  let (r1, state1) ←
    statement.repeat_statement source state val { items := (alloc.vec.Vec.new tree.NodeId), «end» := pos }
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    if val1.«end» = pos
    then
      let r2 ← parser.no_match (alloc.vec.Vec tree.NodeId)
      ok (r2, state1)
    else do
      let r2 ← parser.matched val1.items val1.«end»
      ok (r2, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit (alloc.vec.Vec tree.NodeId))) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_statements_eq : statement.parse_statements = viaDescendL statementsBody := by
  funext src s pos x
  unfold statement.parse_statements viaDescendL statementsBody
  rfl

theorem statements_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p : Nat) :
    ∀ q items, (Spec.grammar st).action src toks .statements p q (.alt 0 (.seq [.list items])) =
      .nodes (Spec.flatten items) := by
  intro q items
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.statementsAction]

theorem statements_body (st : Spec.Stubs) : (Spec.grammar st).body .statements =
    .choice ([] ++ [statementsAlt]) := rfl

theorem statements_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .statements = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem statements_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hr : Room toks) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hfit : SeedsFit .statements seeds pos.val)
    (hP : ListSpec st toks src .statement statement.parse_statement x) :
    AltSpecV st toks src seeds pos statementsBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n statementsAlt) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .statements pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold statementsBody statement.repeat_statement
  step with repeat_statement_loop_step st toks src seeds hr he x f pos hf
    (fun e he' => by
      rcases Nat.eq_or_lt_of_le he' with h | h
      · rw [← h]; exact SeedsFit.lower (rule' := .statement) hfit (by simp [rank])
      · exact SeedsFit.later (SeedsFit.lower (rule' := .statement) hfit (by simp [rank])) h)
    hP (toks.val.length - pos.val + 1) s ⟨alloc.vec.Vec.new tree.NodeId, pos⟩ [] (by simp only []; scalar_tac)
    (Nat.le_refl _) hp (by unfold SeqL; simp [alloc.vec.Vec.new]; scalar_tac) hg hml hm hms as ⟨r1, s1, g1, g2, g3⟩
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
      cases e with
      | InvalidSyntax o => exact plusN_error st src toks _ _ _ g3
      | TooDeep o => exact plusN_none st src toks _ _ _ _ g3
      | TooLarge => exact g3
  | Continue q =>
    simp only [unbranch] at hcf
    subst hcf
    obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c7, c8, c9, c10⟩ := g3
    simp only [] at c1 c2 c3 c6 c8 c9 c10
    have hnew : (alloc.vec.Vec.new tree.NodeId).val = [] := rfl
    rw [hnew, List.nil_append] at c6
    simp only [List.nil_append] at c10
    by_cases hend : q.«end» = pos
    · simp only [hend, ↓reduceIte]
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
      have hacc : acc' = [] := by
        by_contra hne
        have := c9 hne
        rw [hend] at this
        exact absurd this (Nat.lt_irrefl _)
      subst hacc
      exact ⟨g1, g2, trivial, trivial, ⟨c4, c5⟩, plusN_fail st src toks _ _ _ _ (by simpa using c10)⟩
    · have hne := hend
      simp only [hend, ↓reduceIte]
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (some _)›
      obtain ⟨a', rest, hacc⟩ : ∃ a' rest, acc' = a' :: rest := by
        cases acc' with
        | nil => exact absurd (by scalar_tac) hne
        | cons a rest => exact ⟨a, rest, rfl⟩
      subst hacc
      have hmeans := c7.meansAll
      rw [← c6] at hmeans
      refine ⟨g1, g2, ⟨by scalar_tac, c1.2, Or.inl (by have := c1.1; rw [c6]; scalar_tac), ?_⟩,
        ?_, ⟨c4, c5⟩, ⟨.seq [.list (a' :: rest)], plusN_ok st src toks _ _ _ _ a' rest (by simpa using c10),
          Spec.flatten (a' :: rest), statements_actions st _ _ _ _, ?_⟩⟩
      · exact fun id hid => by simpa [viewOf, treeView] using MeansAll.lt hmeans id hid
      · rcases c3 with h | h
        · exact absurd (by scalar_tac) hne
        · exact h
      · exact hmeans

theorem statements_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hP : ListSpec st toks src .statement statement.parse_statement x) :
    RawSpecL st toks src .statements statementsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altV st toks src seeds .statements _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specV st toks src seeds pos x _ _ _ 0 _
      (statements_alt st toks src seeds pos x _ (by scalar_tac) hr he hp hfit hP))
  rw [chain_run st _ _ .statements pos.val [] statementsAlt (statements_not_leftRec st)
    (statements_body st) n]
  rfl

theorem parse_statements_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val → ListSpec st toks src .statement statement.parse_statement c) :
    ListSpec st toks src .statements statement.parse_statements b := by
  rw [parse_statements_eq]
  exact desc_list_step st toks src .statements statementsBody b
    (fun c hc => statements_raw_step st toks src hr c (hS c hc))

end seedbed_python.parser
