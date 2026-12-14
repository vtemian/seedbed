import Proofs.Parser.ExceptBlock
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def exceptStarA0 : Spec.Peg Spec.Rule :=
  .seq [.tok .KwExcept, .tok .Star, .ref .expression, .tok .Colon, .ref .block]

def exceptStarA1 : Spec.Peg Spec.Rule :=
  .seq [.tok .KwExcept, .tok .Star, .ref .expression, .tok .KwAs, .tok .Name, .tok .Colon, .ref .block]

def exceptStarA2 : Spec.Peg Spec.Rule :=
  .seq [.tok .KwExcept, .tok .Star, .ref .expressions, .tok .Colon, .ref .block]

def exceptStarHead : List (RuleFn × Spec.Peg Spec.Rule) :=
  [(compound.except_star_type, exceptStarA0), (compound.except_star_named, exceptStarA1)]

def exceptStarLast : RuleFn × Spec.Peg Spec.Rule := (compound.except_star_types, exceptStarA2)

theorem parse_except_star_block_eq : compound.parse_except_star_block =
    viaDescend (altChain exceptStarHead exceptStarLast) := by
  funext src s pos x
  unfold compound.parse_except_star_block viaDescend altChain exceptStarHead exceptStarLast orElse
  rfl

theorem except_star_block_body (st : Spec.Stubs) : (Spec.grammar st).body .except_star_block =
    .choice (exceptStarHead.map Prod.snd ++ [exceptStarLast.2]) := rfl

theorem except_star_block_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .except_star_block = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem except_star_block_actions (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) :
    (∀ (a a' : Nat) (ev : Spec.Node) (e : Nat) (bs : List Spec.Node) (p q : Nat),
      (Spec.grammar st).action src toks .except_star_block p q
        (.alt 0 (.seq ([.tok a, .tok a'] ++ [.val (.node ev), .tok e, .val (.nodes bs)]))) =
        .node (.exceptHandler (some ev) none bs (Spec.extra toks p q))) ∧
    (∀ (a a' : Nat) (ev : Spec.Node) (e j k : Nat) (bs : List Spec.Node) (p q : Nat),
      (Spec.grammar st).action src toks .except_star_block p q
        (.alt 1 (.seq ([.tok a, .tok a'] ++
          [.val (.node ev), .tok e, .tok j, .tok k, .val (.nodes bs)]))) =
        .node (.exceptHandler (some ev) (some (Spec.tokSpan toks j)) bs (Spec.extra toks p q))) ∧
    (∀ (a a' : Nat) (ev : Spec.Node) (e : Nat) (bs : List Spec.Node) (p q : Nat),
      (Spec.grammar st).action src toks .except_star_block p q
        (.alt 2 (.seq ([.tok a, .tok a'] ++ [.val (.node ev), .tok e, .val (.nodes bs)]))) =
        .node (.exceptHandler (some ev) none bs (Spec.extra toks p q))) := by
  refine ⟨fun a a' ev e bs p q => ?_, fun a a' ev e j k bs p q => ?_, fun a a' ev e bs p q => ?_⟩
  all_goals simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.exceptStarBlockAction]

theorem except_star_block_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (hr : Room toks) (x : Usize)
    (hE : RuleSpec st toks src .expression expression.parse_expression x)
    (hEs : RuleSpec st toks src .expressions expression.parse_expressions x)
    (hB : ListSpec st toks src .block compound.parse_block x) :
    RawSpecS st toks src .except_star_block (altChain exceptStarHead exceptStarLast) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  have hf : ((x.val + 1) / 2 - 1) ≤ x.val / 2 := by scalar_tac
  have ha := except_star_block_actions st (specSrc src) (specToks toks)
  have hstar : ∀ k' : token.TokenKind,
      k'.read_discriminant = token.TokenKind.Star.read_discriminant ↔ k' = token.TokenKind.Star :=
    fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]
  refine raw_of_altS st toks src seeds .except_star_block _ x pos s _ (fun n => ?_) hg hml hm hms
    (altChain_specS_ctx st toks src seeds pos x _
      (ActQ st (specSrc src) (specToks toks) .except_star_block pos.val) exceptStarLast
      exceptStarHead 0 True ?_ trivial)
  · rw [chain_run st _ _ .except_star_block pos.val (exceptStarHead.map Prod.snd) exceptStarLast.2
      (except_star_block_not_leftRec st) (except_star_block_body st) n]
    rfl
  · refine ⟨fun _ => ?_, fun _ => ?_, fun hP => ?_⟩
    · rw [except_star_type_eq]
      exact two_alt st toks src seeds he pos x _ .Star hstar (by simp) _ _ _
        (fun s hg hml hm hms q hq hlt _hk _hk1 => by
          rw [type_clause_eq]
          exact colon_clause_agree st toks src seeds hr he .except_star_block .expression
            expression.parse_expression pos x _ hf q (by scalar_tac) hlt (SeedsFit.later hfit (by scalar_tac))
            (fun e he' => SeedsFit.later hfit (by scalar_tac)) hE hB [.tok pos.val, .tok (pos.val + 1)] 0
            (fun ev e bs p q' => (ha.1 pos.val (pos.val + 1) ev e bs p q')) s hg hml hm hms)
    · rw [except_star_named_eq]
      exact two_alt st toks src seeds he pos x _ .Star hstar (by simp) _ _ _
        (fun s hg hml hm hms q hq hlt _hk _hk1 => by
          exact named_clause_agree st toks src seeds hr he .except_star_block pos x _ hf q (by scalar_tac)
            hlt (SeedsFit.later hfit (by scalar_tac)) (fun e he' => SeedsFit.later hfit (by scalar_tac)) hE hB
            [.tok pos.val, .tok (pos.val + 1)] 1
            (fun ev e j k bs p q' => (ha.2.1 pos.val (pos.val + 1) ev e j k bs p q')) s hg hml hm hms)
    · rw [show exceptStarLast.1 = exceptTwo .Star compound.types_clause from except_star_types_eq,
        types_clause_eq]
      exact two_alt st toks src seeds he pos x _ .Star hstar (by simp) _ _ _
        (fun s hg hml hm hms q hq hlt hk hk1 => by
          exact types_clause_agree st toks src seeds hr he .except_star_block pos x _ hf q (by scalar_tac) hlt
            (SeedsFit.later hfit (by scalar_tac)) (SeedsFit.later hfit (by scalar_tac))
            (fun e he' => SeedsFit.later hfit (by scalar_tac)) hEs hB [.tok pos.val, .tok (pos.val + 1)] 2
            (by rw [hq]; exact tail_fail_two st _ _ pos.val .Star _ hk hk1 hP.1.2)
            (fun ev e bs p q' => (ha.2.2 pos.val (pos.val + 1) ev e bs p q')) s hg hml hm hms)

theorem parse_except_star_block_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .expression expression.parse_expression c)
    (hEs : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .expressions expression.parse_expressions c)
    (hB : ∀ c, c.val + 1 = b.val → ListSpec st toks src .block compound.parse_block c) :
    StmtSpec st toks src .except_star_block compound.parse_except_star_block b := by
  rw [parse_except_star_block_eq]
  exact desc_stmt_step st toks src .except_star_block (altChain exceptStarHead exceptStarLast) b
    (fun c hc => except_star_block_raw_step st toks src hr c (hE c hc) (hEs c hc) (hB c hc))

end seedbed_python.parser
