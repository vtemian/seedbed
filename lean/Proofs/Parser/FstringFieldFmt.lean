import Proofs.Parser.FstringSpanned
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem agree_optref_err (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (N : Spec.Rule)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    {Q Q' : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop} {e : error.ParseError}
    (h : Agree (fun n => Spec.run (Spec.grammar st) src toks n [] p N) f Q' L (.Err e)) :
    Agree (fun n => SQ st src toks n (.opt (.ref N) :: rest) acc p) f Q L (.Err e) := by
  cases e with
  | InvalidSyntax o => exact optref_error_ev st src toks N rest acc p h
  | TooDeep o => exact optref_none st src toks N rest acc p f h
  | TooLarge => exact h

theorem field_fmt_spec (h32 : U32.max < Usize.max) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (he : EndsEof toks) (hfit : SeedsFit .fstring_replacement_field seeds pos.val)
    (hF : RuleSpec st toks src .fstring_full_format_spec string.parse_fstring_full_format_spec x)
    (state2 : Parser) (hg : Good toks state2) (hml : state2.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf state2) state2.memo.val)
    (hms : MemoSolid toks state2.memo.val) (hp : pos.val < toks.val.length)
    (value : tree.NodeId) (vv : Spec.Node) (hmv : Means (viewOf state2) value vv)
    (debug : Bool) (eqT : Spec.PTree Spec.Value) (heq : Spec.isSome' eqT = debug)
    (conversion : Option tree.NodeId) (cv : Option Spec.Node) (hconv : MeansO (viewOf state2) conversion cv)
    (hsc : ∀ c, cv = some c → Spanned c) (convT : Spec.PTree Spec.Value) (hcT : Spec.optNode convT = cv)
    (after_bang : Usize) (hpa : pos.val < after_bang.val) (hab : after_bang.val < toks.val.length) :
    fieldFmt src state2 x pos value debug conversion after_bang ⦃ r s' =>
      AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n [.opt (.ref .fstring_full_format_spec), .tok .Rbrace]
          [.tok pos.val, .val (.node vv), eqT, convT] after_bang.val) f
        (FieldQ st src toks pos) state2 r s' ⦄ := by
  unfold fieldFmt
  step with hF seeds state2 after_bang he (SeedsFit.later hfit hpa) hg hab hml hm hms as ⟨r3, s3, h3⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h3
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ .fstring_full_format_spec _ _ hf _ g6)
    (Q := fun _ _ => True) (fun _ _ _ => trivial)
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
      exact ⟨g1, g2, trivial, trivial, trivial, agree_optref_err st _ _ _ _ _ _ _ hAA⟩
  | Continue val3 =>
    simp only [unbranch] at hcf
    subst hcf
    cases val3 with
    | none =>
      simp only []
      rw [show fieldClose src s3 pos value debug conversion after_bang none =
        fieldClose2 src s3 pos value debug conversion none after_bang by unfold fieldClose; simp only [bind_ok]; rfl]
      step with field_close_spec h32 st toks src seeds hr pos f s3 g1 g5 g7 hp value vv
        (hmv.grow g2.2) debug eqT heq conversion cv (hconv.grow g2.2) hsc convT hcT none none trivial
        (fun c h => nomatch h) (.opt none) rfl after_bang hpa as ⟨r4, s4, ha⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
      exact ⟨a1, g2.trans a2, a3, a4, a5, lift_optref_miss st _ _ _ _ _ _ f hAA a6⟩
    | some hit =>
      simp only []
      obtain ⟨fn, hsa, hmf⟩ := g6
      have hev := ev_run hsa
      rw [show fieldClose src s3 pos value debug conversion after_bang (some hit) =
        fieldClose2 src s3 pos value debug conversion (some hit.value) hit.«end» by unfold fieldClose; simp only [bind_ok]; rfl]
      obtain ⟨g31, g32, g33⟩ := g3
      step with field_close_spec h32 st toks src seeds hr pos f s3 g1 g5 g7 hp value vv
        (hmv.grow g2.2) debug eqT heq conversion cv (hconv.grow g2.2) hsc convT hcT (some hit.value) (some fn)
        hmf (fun c h => by cases h; exact fmt_spanned st _ _ _ _ _ hsa) (.opt (some (.val (.node fn)))) rfl
        hit.«end» (by scalar_tac) as ⟨r4, s4, ha⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
      exact ⟨a1, g2.trans a2, a3, a4, a5, lift_optref_hit st _ _ _ _ _ _ _ _ f hev a6⟩

end seedbed_python.parser
