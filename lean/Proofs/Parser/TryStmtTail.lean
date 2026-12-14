import Proofs.Parser.TryStmtTailFin
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def TryTailPost (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (acc : List (Spec.PTree Spec.Value)) (s' : Parser) :
    core.result.Result compound.TryTail error.ParseError → Prop
  | .Ok t => pos.val ≤ t.«end».val ∧ t.«end».val ≤ toks.val.length ∧
      (t.«end».val = pos.val ∨ NotEof toks t.«end».val) ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      ∃ oo fo, Eventually (fun n => SQ st (specSrc src) (specToks toks) n tryTailItems acc pos.val)
        (.ok (.seq (acc ++ [optT oo, optT fo])) t.«end».val) ∧
        MeansAll (viewOf s') t.orelse.val (oo.getD []) ∧ MeansAll (viewOf s') t.finalbody.val (fo.getD [])
  | .Err (.InvalidSyntax _) =>
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n tryTailItems acc pos.val) .error
  | .Err (.TooDeep _) => SQ st (specSrc src) (specToks toks) f tryTailItems acc pos.val = none
  | .Err .TooLarge => (viewOf s').Big

theorem try_tail_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (he : EndsEof toks) (x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (pos : Usize)
    (p0 : Nat) (hp0 : p0 < pos.val) (hfit0 : SeedsFit .try_stmt seeds p0)
    (hlt : pos.val < toks.val.length)
    (hE : ListSpec st toks src .else_block compound.parse_else_block x)
    (hF : ListSpec st toks src .finally_block compound.parse_finally_block x)
    (acc : List (Spec.PTree Spec.Value))
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    compound.try_tail src s x pos ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      TryTailPost st toks src seeds pos f acc s' r ⦄ := by
  unfold compound.try_tail
  step with hE seeds s pos he (SeedsFit.later hfit0 hp0) hg hlt hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h1
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨b1, b2, ?_⟩
      cases e with
      | InvalidSyntax o => exact ev_optref_error st _ _ .else_block _ acc pos.val (ev_run b6)
      | TooDeep o =>
        exact optref_none_at st _ _ .else_block _ acc pos.val f
          (run_none_of_parseRule (parseRule_none_le st _ _ hf b6))
      | TooLarge => exact b6
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only [bind_ok]
      refine WP.spec_mono (try_tail_fin_spec st toks src seeds he x f hf pos
        (SeedsFit.later hfit0 hp0) hlt hF (acc ++ [.opt none]) (alloc.vec.Vec.new tree.NodeId) []
        s1 b1 (by rw [b2.1]; exact hml) b5 b7 (MeansAll.nil _)) ?_
      rintro ⟨r, s2⟩ ⟨c1, c2, c3⟩
      refine ⟨c1, b2.trans c2, ?_⟩
      have hev := ev_run b6
      match r, c3 with
      | .Ok t, ⟨d1, d2, d3, d4, d5, d6, d7, fo, d8, d9⟩ =>
        refine ⟨d2, d3, d4, d5, d6, none, fo,
          lift_optref_miss_ev st _ _ .else_block _ acc pos.val hev (by simpa [optT] using d8), ?_, d9⟩
        simp only [Option.getD_none]
        rw [d1]
        exact MeansAll.nil _
      | .Err (.InvalidSyntax _), d =>
        exact lift_optref_miss_ev st _ _ .else_block _ acc pos.val hev d
      | .Err (.TooDeep _), d =>
        exact sq_optref_miss_none st _ _ .else_block _ acc pos.val f hev d
      | .Err .TooLarge, d => exact d
    | some hit =>
      simp only [bind_ok]
      obtain ⟨os, hsE, hmE⟩ := b6
      obtain ⟨c1, c2, c3, c4⟩ := b3
      have hlt2 : hit.«end».val < toks.val.length := notEof_lt he b4
      refine WP.spec_mono (try_tail_fin_spec st toks src seeds he x f hf hit.«end»
        (SeedsFit.later hfit0 (by scalar_tac)) hlt2 hF (acc ++ [optT (some os)]) hit.value os
        s1 b1 (by rw [b2.1]; exact hml) b5 b7 hmE) ?_
      rintro ⟨r, s2⟩ ⟨d1, d2, d3⟩
      refine ⟨d1, b2.trans d2, ?_⟩
      have hev := ev_run hsE
      match r, d3 with
      | .Ok t, ⟨e1, e2, e3, e4, e5, e6, e7, fo, e8, e9⟩ =>
        refine ⟨by scalar_tac, e3, Or.inr (e4.elim (fun h => by rw [h]; exact b4) id), e5, e6,
          some os, fo, lift_optref_hit_ev st _ _ .else_block _ acc pos.val _ _ hev
            (by simpa [optT] using e8), ?_, e9⟩
        simp only [Option.getD_some]
        rw [e1]
        exact e7
      | .Err (.InvalidSyntax _), e =>
        exact lift_optref_hit_ev st _ _ .else_block _ acc pos.val _ _ hev e
      | .Err (.TooDeep _), e =>
        exact sq_optref_hit_none st _ _ .else_block _ acc pos.val _ _ f hev e
      | .Err .TooLarge, e => exact e

end seedbed_python.parser
