import Proofs.Parser.ArgItem
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem choose_ok {A B : Option (Spec.Res Spec.Value)} {i : Nat} {t : Spec.PTree Spec.Value} {q : Nat}
    (h : A.bind (chooseNext i B) = some (.ok t q)) :
    (∃ t1, A = some (.ok t1 q)) ∨ (A = some .fail ∧ B = some (.ok t q)) := by
  cases A with
  | none => simp at h
  | some a =>
    cases a with
    | ok t1 q1 =>
      simp only [Option.bind_some, chooseNext, Option.some.injEq, Spec.Res.ok.injEq] at h
      exact Or.inl ⟨t1, by rw [h.2]⟩
    | fail => simp only [Option.bind_some, chooseNext] at h; exact Or.inr ⟨rfl, h⟩
    | cutFail => simp [chooseNext] at h
    | error => simp [chooseNext] at h

theorem nf_ok {X : Option (Spec.Res Spec.Value)} {toks : List Spec.Tok} {k : token.TokenKind}
    {t : Spec.PTree Spec.Value} {q : Nat} (h : X.bind (nfK toks k) = some (.ok t q)) :
    ∃ t1, X = some (.ok t1 q) := by
  cases X with
  | none => simp at h
  | some a =>
    cases a with
    | ok t1 q1 =>
      simp only [Option.bind_some, nfK] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, Spec.Res.ok.injEq] at h
        exact ⟨t1, by rw [h.2]⟩
    | fail => simp [nfK] at h
    | cutFail => simp [nfK] at h
    | error => simp [nfK] at h

theorem arg_cx_ref (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat) (N : Spec.Rule) :
    cx st src toks p n (.ref N) = Spec.run (Spec.grammar st) src toks n [] p N := by
  simp [cx, Spec.exec, Spec.seedFor]

theorem arg_elem_adv (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (p q : Nat)
    (t : Spec.PTree Spec.Value) (hp : p ≤ toks.val.length)
    (h : Eventually (fun n => cx st (specSrc src) (specToks toks) p n elemA) (.ok t q)) : p < q := by
  obtain ⟨n0, hn⟩ := h
  have h0 := hn n0 (Nat.le_refl _)
  beta_reduce at h0
  have hl : p ≤ (specToks toks).length := by simpa [specToks] using hp
  have hR : ∀ N, Spec.Rule.advances N = true → ∀ t1, cx st (specSrc src) (specToks toks) p n0 (.ref N) =
      some (.ok t1 q) → p < q := by
    intro N hN t1 h1
    rw [arg_cx_ref] at h1
    exact Spec.run_adv (specSrc src) (specToks toks) (Spec.grammar st) (adv := Spec.Rule.advances)
      (Spec.grammar_body_advancing st) n0 p N hl hN t1 q h1
  rw [cx_choice2] at h0
  rcases choose_ok h0 with ⟨t1, h1⟩ | ⟨_, h1⟩
  · exact hR _ rfl t1 h1
  · rcases choose_ok h1 with ⟨t2, h2⟩ | ⟨_, h2⟩
    · rw [nf_eq_gen st _ _ p n0 argX .Equal rfl] at h2
      obtain ⟨t3, h3⟩ := nf_ok h2
      rw [cx_choice2] at h3
      rcases choose_ok h3 with ⟨t4, h4⟩ | ⟨_, h4⟩
      · exact hR _ rfl t4 h4
      · rcases choose_ok h4 with ⟨t5, h5⟩ | ⟨_, h5⟩
        · rw [nf_eq_gen st _ _ p n0 (.ref .expression) .ColonEqual rfl] at h5
          obtain ⟨t6, h6⟩ := nf_ok h5
          exact hR _ rfl t6 h6
        · simp at h5
    · simp at h2

theorem ga_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks)
    (hfT : SeedsFit .starred_expression seeds (pos.val + 1))
    (hfA : SeedsFit .assignment_expression seeds (pos.val + 1))
    (hfE : SeedsFit .expression seeds (pos.val + 1))
    (hT : RuleSpec st toks src .starred_expression argument.parse_starred_expression y)
    (hA : RuleSpec st toks src .assignment_expression expression.parse_assignment_expression y)
    (hE : RuleSpec st toks src .expression expression.parse_expression y) :
    AltSpec st toks src seeds pos (tokThen .Comma argItemFn) y
      (fun n => GA st src toks n pos.val) f SepQA := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold tokThen
  step with at_kind_spec s pos .Comma (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Comma ht hlt hkk
    step as ⟨i1, hi1⟩
    have hnx : i1.val < toks.val.length := by rw [hi1]; exact next_lt_at he ht hlt hkk (by simp)
    step with elem_alt st toks src seeds i1 y f hf he hnx (by rw [hi1]; exact hfT) (by rw [hi1]; exact hfA)
      (by rw [hi1]; exact hfE) hT hA hE s hg hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1
    have hF : (fun n => GA st src toks n pos.val) =
        fun n => cx st (specSrc src) (specToks toks) i1.val n elemA := by
      funext n
      rw [ga_yes st src toks n pos.val hk', hi1]
    rw [hF]
    exact ⟨g1, g2, g3.shift (by scalar_tac), g4, g5, g6⟩
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => ga_no st src toks n pos.val
      (kindAt_of_not_at toks s pos.val .Comma ht (fun h => hb (hbb.mpr h))))⟩

end seedbed_python.parser
