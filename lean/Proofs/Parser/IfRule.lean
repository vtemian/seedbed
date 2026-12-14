import Proofs.Parser.IfChain
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem if_chain_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (R : Spec.Rule) (hR : R = .if_stmt ∨ R = .elif_stmt) (kw : token.TokenKind)
    (hkw : ∀ k', k'.read_discriminant = kw.read_discriminant ↔ k' = kw) (hkc : kw ≠ .EndOfFile)
    (hl : (Spec.grammar st).leftRec R = false)
    (hbody : (Spec.grammar st).body R = .choice ([ifAlt0 kw] ++ [ifAlt1 kw]))
    (hr : Room toks) (x : Usize)
    (hN : RuleSpec st toks src .named_expression expression.parse_named_expression x)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (hE : ListSpec st toks src .else_block compound.parse_else_block x)
    (hI : StmtSpec st toks src .elif_stmt compound.parse_elif_stmt x) :
    RawSpecS st toks src R (ifChainFn kw) x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altS st toks src seeds R _ x pos s _ (fun n => ?_) hg hml hm hms
    (if_chain_alt st toks src seeds R hR kw hkw hkc pos x _ (by scalar_tac) hfit he hp hr hN hB hE hI)
  rw [chain_run st _ _ R pos.val [ifAlt0 kw] (ifAlt1 kw) hl hbody n]
  rfl

theorem parse_if_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .named_expression expression.parse_named_expression c)
    (hB : ∀ c, c.val + 1 = b.val → ListSpec st toks src .block compound.parse_block c)
    (hE : ∀ c, c.val + 1 = b.val → ListSpec st toks src .else_block compound.parse_else_block c)
    (hI : ∀ c, c.val + 1 = b.val → StmtSpec st toks src .elif_stmt compound.parse_elif_stmt c) :
    StmtSpec st toks src .if_stmt compound.parse_if_stmt b := by
  rw [parse_if_stmt_eq]
  exact desc_stmt_step st toks src .if_stmt (ifChainFn .KwIf) b
    (fun c hc => if_chain_raw_step st toks src .if_stmt (Or.inl rfl) .KwIf
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by intro h; cases h)
      (if_not_leftRec st) (if_body st) hr c (hN c hc) (hB c hc) (hE c hc) (hI c hc))

theorem parse_elif_stmt_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .named_expression expression.parse_named_expression c)
    (hB : ∀ c, c.val + 1 = b.val → ListSpec st toks src .block compound.parse_block c)
    (hE : ∀ c, c.val + 1 = b.val → ListSpec st toks src .else_block compound.parse_else_block c)
    (hI : ∀ c, c.val + 1 = b.val → StmtSpec st toks src .elif_stmt compound.parse_elif_stmt c) :
    StmtSpec st toks src .elif_stmt compound.parse_elif_stmt b := by
  rw [parse_elif_stmt_eq]
  exact desc_stmt_step st toks src .elif_stmt (ifChainFn .KwElif) b
    (fun c hc => if_chain_raw_step st toks src .elif_stmt (Or.inr rfl) .KwElif
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by intro h; cases h)
      (elif_not_leftRec st) (elif_body st) hr c (hN c hc) (hB c hc) (hE c hc) (hI c hc))

end seedbed_python.parser
