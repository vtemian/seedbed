import Proofs.Parser.ExceptAlts
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def exceptA0 : Spec.Peg Spec.Rule :=
  .seq [.tok .KwExcept, .ref .expression, .tok .Colon, .ref .block]

def exceptA1 : Spec.Peg Spec.Rule :=
  .seq [.tok .KwExcept, .ref .expression, .tok .KwAs, .tok .Name, .tok .Colon, .ref .block]

def exceptA2 : Spec.Peg Spec.Rule :=
  .seq [.tok .KwExcept, .ref .expressions, .tok .Colon, .ref .block]

def exceptA3 : Spec.Peg Spec.Rule := .seq [.tok .KwExcept, .tok .Colon, .ref .block]

def exceptBlockHead : List (RuleFn × Spec.Peg Spec.Rule) :=
  [(compound.except_type, exceptA0), (compound.except_named, exceptA1),
    (compound.except_types, exceptA2)]

def exceptBlockLast : RuleFn × Spec.Peg Spec.Rule := (compound.except_bare, exceptA3)

theorem parse_except_block_eq : compound.parse_except_block =
    viaDescend (altChain exceptBlockHead exceptBlockLast) := by
  funext src s pos x
  unfold compound.parse_except_block viaDescend altChain exceptBlockHead exceptBlockLast orElse
  rfl

theorem except_block_body (st : Spec.Stubs) : (Spec.grammar st).body .except_block =
    .choice (exceptBlockHead.map Prod.snd ++ [exceptBlockLast.2]) := rfl

theorem except_block_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .except_block = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem except_block_actions (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) :
    (∀ (a : Nat) (ev : Spec.Node) (e : Nat) (bs : List Spec.Node) (p q : Nat),
      (Spec.grammar st).action src toks .except_block p q
        (.alt 0 (.seq ([.tok a] ++ [.val (.node ev), .tok e, .val (.nodes bs)]))) =
        .node (.exceptHandler (some ev) none bs (Spec.extra toks p q))) ∧
    (∀ (a : Nat) (ev : Spec.Node) (e j k : Nat) (bs : List Spec.Node) (p q : Nat),
      (Spec.grammar st).action src toks .except_block p q
        (.alt 1 (.seq ([.tok a] ++ [.val (.node ev), .tok e, .tok j, .tok k, .val (.nodes bs)]))) =
        .node (.exceptHandler (some ev) (some (Spec.tokSpan toks j)) bs (Spec.extra toks p q))) ∧
    (∀ (a : Nat) (ev : Spec.Node) (e : Nat) (bs : List Spec.Node) (p q : Nat),
      (Spec.grammar st).action src toks .except_block p q
        (.alt 2 (.seq ([.tok a] ++ [.val (.node ev), .tok e, .val (.nodes bs)]))) =
        .node (.exceptHandler (some ev) none bs (Spec.extra toks p q))) ∧
    (∀ (a b : Nat) (bs : List Spec.Node) (p q : Nat),
      (Spec.grammar st).action src toks .except_block p q
        (.alt 3 (.seq ([.tok a, .tok b] ++ [.val (.nodes bs)]))) =
        .node (.exceptHandler none none bs (Spec.extra toks p q))) := by
  refine ⟨fun a ev e bs p q => ?_, fun a ev e j k bs p q => ?_, fun a ev e bs p q => ?_,
    fun a b bs p q => ?_⟩
  all_goals simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.exceptBlockAction]

theorem except_block_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hE : RuleSpec st toks src .expression expression.parse_expression x)
    (hEs : RuleSpec st toks src .expressions expression.parse_expressions x)
    (hB : ListSpec st toks src .block compound.parse_block x) :
    RawSpecS st toks src .except_block (altChain exceptBlockHead exceptBlockLast) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  have hf : ((x.val + 1) / 2 - 1) ≤ x.val / 2 := by scalar_tac
  have ha := except_block_actions st (specSrc src) (specToks toks)
  refine raw_of_altS st toks src seeds .except_block _ x pos s _ (fun n => ?_) hg hml hm hms
    (altChain_specS_ctx st toks src seeds pos x _
      (ActQ st (specSrc src) (specToks toks) .except_block pos.val) exceptBlockLast exceptBlockHead 0
      True ?_ trivial)
  · rw [chain_run st _ _ .except_block pos.val (exceptBlockHead.map Prod.snd) exceptBlockLast.2
      (except_block_not_leftRec st) (except_block_body st) n]
    rfl
  · refine ⟨fun _ => ?_, fun _ => ?_, fun hP => ?_, fun _ => ?_⟩
    · rw [except_type_eq]
      exact plain_alt st toks src seeds he pos x _ _ _ _ (fun s hg hml hm hms q hq hlt _hk => by
        rw [type_clause_eq]
        exact colon_clause_agree st toks src seeds hr he .except_block .expression
          expression.parse_expression pos x _ hf q (by scalar_tac) hlt (SeedsFit.later hfit (by scalar_tac))
          (fun e he' => SeedsFit.later hfit (by scalar_tac)) hE hB [.tok pos.val] 0
          (fun ev e bs p q' => (ha.1 pos.val ev e bs p q')) s hg hml hm hms)
    · rw [except_named_eq]
      exact plain_alt st toks src seeds he pos x _ _ _ _ (fun s hg hml hm hms q hq hlt _hk => by
        exact named_clause_agree st toks src seeds hr he .except_block pos x _ hf q (by scalar_tac) hlt
          (SeedsFit.later hfit (by scalar_tac)) (fun e he' => SeedsFit.later hfit (by scalar_tac)) hE hB
          [.tok pos.val] 1
          (fun ev e j k bs p q' => (ha.2.1 pos.val ev e j k bs p q')) s hg hml hm hms)
    · rw [except_types_eq, types_clause_eq]
      exact plain_alt st toks src seeds he pos x _ _ _ _ (fun s hg hml hm hms q hq hlt hk => by
        exact types_clause_agree st toks src seeds hr he .except_block pos x _ hf q (by scalar_tac) hlt
          (SeedsFit.later hfit (by scalar_tac)) (SeedsFit.later hfit (by scalar_tac))
          (fun e he' => SeedsFit.later hfit (by scalar_tac)) hEs hB [.tok pos.val] 2
          (by rw [hq]; exact tail_fail_plain st _ _ pos.val _ hk hP.1.2)
          (fun ev e bs p q' => (ha.2.2.1 pos.val ev e bs p q')) s hg hml hm hms)
    · rw [show exceptBlockLast.1 = exceptTwo .Colon bareClause from except_bare_eq]
      exact two_alt st toks src seeds he pos x _ .Colon
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) bareClause
        [.ref .block] _ (fun s hg hml hm hms q hq hlt _hk _hk1 => by
          exact handler_body_agree st toks src seeds hr he .except_block pos x _ hf none none q
            (SeedsFit.later hfit (by scalar_tac)) hlt (by scalar_tac) none none rfl hB
            [.tok pos.val, .tok (pos.val + 1)] 3
            (fun bs p e => ha.2.2.2 pos.val (pos.val + 1) bs p e) s hg hml hm hms (MeansOpt.none _))

theorem parse_except_block_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hE : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .expression expression.parse_expression c)
    (hEs : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .expressions expression.parse_expressions c)
    (hB : ∀ c, c.val + 1 = b.val → ListSpec st toks src .block compound.parse_block c) :
    StmtSpec st toks src .except_block compound.parse_except_block b := by
  rw [parse_except_block_eq]
  exact desc_stmt_step st toks src .except_block (altChain exceptBlockHead exceptBlockLast) b
    (fun c hc => except_block_raw_step st toks src hr c (hE c hc) (hEs c hc) (hB c hc))

end seedbed_python.parser
