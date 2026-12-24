import Proofs.TypeScript.Parser.Choice
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.atom

open Spec.TypeScript Spec.TypeScript.Initial

private theorem literal_spec (src : Slice U8) (s : Parser) (pos : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (call : Call Value)
    (want : Terminal) (kind : tree.NodeKind) (shape : Shape Node)
    (hk : ∀ t, decodeKind (specSource src) t kind = some shape) :
    literal src s pos want kind ⦃ r out =>
      NodePost (specSource src) s r out
        (eval (owner := .primary_expression) (specSource src) call (.root (specMode s.mode)) pos.val
          (.map (fun tok => Node.mk tok.span shape)
            (.tok (specGoal want.goal) (specTokenKind want.kind)))) ⦄ := by
  unfold literal
  rw [eval_map]
  step with Parser.parser_take_spec s src pos want.goal want.kind h .primary_expression call
    as ⟨r, t, hp⟩
  obtain ⟨hm, hv, ha, hl, hr⟩ := hp
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    refine ⟨hm, hv, ha, hl, ?_⟩
    cases e with
    | Miss => exact ⟨hr.1, by rw [hr.2]; rfl⟩
    | TooLarge => exact hr
    | Lexical _ | SyntaxError _ | Exhausted => rw [hr]; rfl
  | Ok span =>
    obtain ⟨tok, tr, he, ⟨hs, _, hb⟩, ht⟩ := hr
    have hstart : span.start.val ≤ span.stop.val := by
      change (specSpan span).start ≤ (specSpan span).stop
      rw [← hs]
      rw [eval] at he
      split at he
      · contradiction
      next item hi =>
        split at he
        next hw =>
          have hlt : item.span.start < item.span.stop := by
            simpa [hw.2] using (scan_valid hi).1.2.2
          injection he with eq
          rw [← eq]
          exact hlt.le
        · contradiction
    simp [core.result.Result.Insts.CoreOpsTry.branch, he, bindReply, Derivation.append]
    apply Parser.parser_node_hit _ _ _ _ _ _ _ h32 hm hv ha hl ht
    simp [decodeNode, hstart, hb, hk, hs]

theorem primary_atom_spec (src : Slice U8) (s : Parser) (pos : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (call : Call Value) :
    primary_atom src s pos ⦃ r out => NodePost (specSource src) s r out
      (eval (specSource src) call (.root (specMode s.mode)) pos.val Initial.primaryAtom) ⦄ := by
  unfold primary_atom
  rw [Initial.primaryAtom, eval_choice, eval_tag, ite_eq_left (by rfl)]
  apply Post.choice
  · apply WP.spec_mono (Parser.parser_ident_spec s src pos h h32 .primary_expression call)
    rintro ⟨_, _⟩ hi
    exact hi.toNode.mark _ _ _
  · intro r t hn
    cases r with
    | Ok => rfl
    | Err e => cases e <;> first | contradiction | rfl
  intro t hm ht _
  rw [← hm, eval_choice, eval_tag, ite_eq_left (by rfl)]
  apply Post.choice
  · apply WP.spec_mono (literal_spec src t pos ht h32 call ⟨.Normal, .NumericLiteral⟩
      .NumericLiteral .numericLiteral (fun _ => rfl))
    rintro ⟨_, _⟩ hi
    apply Post.mark
    exact hi
  · intro r u hn
    cases r with
    | Ok => rfl
    | Err e => cases e <;> first | contradiction | rfl
  intro u hu hv _
  rw [← hu, eval_choice, eval_tag, ite_eq_left (by rfl)]
  apply Post.choice
  · apply WP.spec_mono (literal_spec src u pos hv h32 call ⟨.Normal, .BigIntLiteral⟩
      .BigIntLiteral .bigIntLiteral (fun _ => rfl))
    rintro ⟨_, _⟩ hi
    apply Post.mark
    exact hi
  · intro r v hn
    cases r with
    | Ok => rfl
    | Err e => cases e <;> first | contradiction | rfl
  intro v hm' hv' _
  rw [← hm', eval_choice, eval_tag, ite_eq_left (by rfl), eval_tag, ite_eq_left (by rfl)]
  apply Post.choice
  · apply WP.spec_mono (literal_spec src v pos hv' h32 call ⟨.Normal, .StringLiteral⟩
      .StringLiteral .stringLiteral (fun _ => rfl))
    rintro ⟨_, _⟩ hi
    apply Post.mark
    exact hi
  · intro r w hn
    cases r with
    | Ok => rfl
    | Err e => cases e <;> first | contradiction | rfl
  intro w hw hw' _
  rw [← hw]
  apply WP.spec_mono (literal_spec src w pos hw' h32 call ⟨.Regex, .Regex⟩
    .RegularExpressionLiteral .regularExpressionLiteral (fun _ => rfl))
  rintro ⟨_, _⟩ hi
  apply Post.mark
  exact hi

end seedbed_typescript.parser.atom
