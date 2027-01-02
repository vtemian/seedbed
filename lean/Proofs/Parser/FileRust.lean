import Proofs.Parser.Entry
import Proofs.Parser.Bridge
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def Significant (t : token.Token) : Bool := Spec.isSignificant (specTok t)

theorem is_significant_eq (kind : token.TokenKind) :
    is_significant kind ⦃ b => b = Spec.isSignificant ⟨kind, 0, 0⟩ ⦄ := by
  unfold is_significant core.cmp.PartialEq.ne.trait_default
  cases kind <;>
    simp [core.cmp.PartialEq.ne.default, token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq,
      Spec.isSignificant, token.TokenKind.read_discriminant]


theorem push_if_eq (b : Bool) (kept : alloc.vec.Vec token.Token) (t : token.Token)
    (h : kept.val.length < Usize.max) :
    (if b = true then alloc.vec.Vec.push kept t else ok kept) ⦃ k =>
      k.val = if b = true then kept.val ++ [t] else kept.val ⦄ := by
  split
  · step*
  · simp_all

theorem append_significant_loop_eq (tokens : Slice token.Token) (kept : alloc.vec.Vec token.Token)
    (index : Usize) (hi : index.val ≤ tokens.length)
    (hk : kept.val.length + (tokens.length - index.val) ≤ Usize.max) :
    append_significant_loop tokens kept index ⦃ v =>
      v.val = kept.val ++ (tokens.val.drop index.val).filter Significant ⦄ := by
  unfold append_significant_loop
  dsimp only
  split
  · step as ⟨t, ht⟩
    step with is_significant_eq as ⟨b, hb⟩
    step with push_if_eq b kept t (by scalar_tac) as ⟨kept1, hk1⟩
    step as ⟨index1, hi1⟩
    step with append_significant_loop_eq tokens kept1 index1 (by scalar_tac)
      (by rw [hk1]; split <;> (try simp only [List.length_append, List.length_singleton]) <;> scalar_tac) as ⟨v, hv⟩
    rw [hv, hk1, hi1]
    have hlt : index.val < tokens.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hlt, List.filter_cons, ← ht]
    have hs : Significant t = b := by
      rw [hb]; rfl
    rw [hs]
    split <;> simp_all
  · rename_i hn
    step*
    have : tokens.val.length ≤ index.val := by scalar_tac
    simp [List.drop_eq_nil_of_le this]
termination_by tokens.length - index.val
decreasing_by scalar_decr_tac

theorem significant_loop_eq (tokens : Slice token.Token) (kept : alloc.vec.Vec token.Token)
    (index : Usize) (hi : index.val ≤ tokens.length) (hk : kept.val.length ≤ index.val) :
    append_significant_loop tokens kept index ⦃ v =>
      v.val = kept.val ++ (tokens.val.drop index.val).filter Significant ⦄ :=
  append_significant_loop_eq tokens kept index hi (by scalar_tac)

theorem append_significant_eq (tokens : Slice token.Token) (kept : alloc.vec.Vec token.Token)
    (h : kept.val.length + tokens.length ≤ Usize.max) :
    append_significant tokens kept ⦃ v => v.val = kept.val ++ tokens.val.filter Significant ⦄ := by
  unfold append_significant
  step with append_significant_loop_eq tokens kept 0#usize (by simp) (by simpa using h) as ⟨v, hv⟩
  simpa using hv

theorem significant_tokens_eq (tokens : Slice token.Token) :
    significant_tokens tokens ⦃ v => v.val = tokens.val.filter Significant ⦄ := by
  unfold significant_tokens append_significant alloc.vec.Vec.with_capacity
  step with significant_loop_eq tokens (alloc.vec.Vec.new token.Token) 0#usize (by simp)
    (by simp) as ⟨v, hv⟩
  simpa using hv

theorem ends_with_eq (tokens : Slice token.Token) :
    ends_with_end_of_file tokens ⦃ b =>
      b = Spec.endsWithEndOfFile (tokens.val.map specTok) ⦄ := by
  unfold ends_with_end_of_file
  dsimp only
  split
  · step as ⟨i, hi⟩
    step as ⟨t, ht⟩
    have hk : token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq t.kind token.TokenKind.EndOfFile =
        ok (decide (t.kind = .EndOfFile)) := by
      cases t.kind <;>
        simp [token.TokenKind.Insts.CoreCmpPartialEqTokenKind.eq, token.TokenKind.read_discriminant]
    rw [hk]
    simp only [WP.spec_ok]
    have hl : tokens.val.length ≠ 0 := by scalar_tac
    have hg : tokens.val.getLast? = some t := by
      have : i.val = tokens.val.length - 1 := by scalar_tac
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_one_lt hl), ht]
      simp [this]
    simp [Spec.endsWithEndOfFile, List.getLast?_map, hg, specTok]
  · have : tokens.val.length = 0 := by scalar_tac
    simp [WP.spec_ok, Spec.endsWithEndOfFile, List.length_eq_zero_iff.mp this]

theorem significant_tokens_exact (tokens : Slice token.Token) (sig : alloc.vec.Vec token.Token)
    (hs : sig.val = tokens.val.filter Significant) : significant_tokens tokens = ok sig := by
  obtain ⟨v, hv, h⟩ := result_witness (significant_tokens_eq tokens)
  rw [hv, alloc.vec.Vec.ext v sig (h.trans hs.symm)]

theorem start_significant_eq (tokens : Slice token.Token) (sig : alloc.vec.Vec token.Token)
    (hs : sig.val = tokens.val.filter Significant) : start_parser tokens = start_significant sig := by
  rw [start_parser, significant_tokens_exact tokens sig hs, bind_ok]

theorem start_parser_correct (tokens : Slice token.Token) (h32 : U32.max < Usize.max)
    (hlen : tokens.length + 2 ≤ Usize.max) :
    start_parser tokens ⦃ r => match r with
      | .Ok p => p.tokens.val = tokens.val.filter Significant ∧
          Spec.endsWithEndOfFile (specToks p.tokens) = true ∧ Good p.tokens p ∧ Room p.tokens ∧
          p = ⟨p.tokens, p.openers, emptyTree, p.memo, false⟩ ∧ AllUnknown p.memo.val ∧
          p.memo.val.length = p.tokens.val.length
      | .Err e => e = .TooLarge ∨ ((∃ o, e = .InvalidSyntax o) ∧
          Spec.endsWithEndOfFile ((tokens.val.map specTok).filter Spec.isSignificant) = false) ⦄ := by
  unfold start_parser start_significant alloc.vec.Vec.with_capacity
  step with significant_tokens_eq as ⟨sig, hsig⟩
  split
  · simp
  rename_i hsmall
  simp only [parser.MAX_TOKENS] at hsmall
  step with ends_with_eq as ⟨b, hb⟩
  have e : (tokens.val.map specTok).filter Spec.isSignificant = sig.val.map specTok := by
    rw [hsig, List.filter_map]
    rfl
  have hd : sig.deref.val = sig.val := by simp [alloc.vec.Vec.deref]
  rw [hd] at hb
  split
  · rename_i hbt
    step as ⟨memo, hml, hmu, hvalid⟩
    step*
    have hc : Spec.endsWithEndOfFile (specToks sig) = true := by rw [← hbt]; exact hb.symm
    have hlen2 : sig.val.length ≤ tokens.val.length := by
      rw [hsig]; exact List.length_filter_le _ _
    have hmlen : memo.val.length = sig.val.length := by
      simpa using hml
    refine ⟨hsig, hc, ⟨rfl, fun i hi rule => ?_, ⟨hvalid (by scalar_tac), by simp⟩⟩,
      ⟨h32, by scalar_tac, by scalar_tac⟩, hmu, hmlen⟩
    simp only [] at hi ⊢
    rw [hmu i hi rule]
    trivial
  · rename_i hbf
    simp only [WP.spec_ok]
    refine Or.inr ⟨⟨_, rfl⟩, ?_⟩
    rw [e]
    simpa [hb] using hbf

end seedbed_python.parser
