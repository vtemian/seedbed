import Proofs.Parser.KwGather2
import Proofs.Parser.StarNamedExpressions
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def KGPost (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (N : Spec.Rule) (f : Nat) (pos : Usize) (s' : Parser) :
    core.result.Result (Option (Hit argument.KeywordGather)) error.ParseError → Prop
  | .Ok (some hit) =>
      pos.val < hit.«end».val ∧ hit.«end».val ≤ toks.val.length ∧ hit.value.«end» = hit.«end» ∧
      SolidEnd toks hit.«end».val ∧
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val ∧
      hit.value.starred.val.length + hit.value.keywords.val.length + pos.val ≤ hit.«end».val + 1 ∧
      ∃ L : List (Spec.PTree Spec.Value),
        (∀ rest acc x, Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest
            (acc ++ [.list L]) hit.«end».val) x →
          Eventually (fun n => SQ st (specSrc src) (specToks toks) n
            (.gather (.tok .Comma) (.ref N) :: rest) acc pos.val) x) ∧
        (∀ rest acc, SQ st (specSrc src) (specToks toks) f rest (acc ++ [.list L]) hit.«end».val = none →
          SQ st (specSrc src) (specToks toks) f (.gather (.tok .Comma) (.ref N) :: rest) acc pos.val = none) ∧
        KSplit (viewOf s') hit.value.starred.val hit.value.keywords.val (Spec.nodesOf L) ∧
        (∀ id ∈ hit.value.starred.val ++ hit.value.keywords.val, id.val < (viewOf s').nodes.length)
  | .Ok none =>
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧ MemoSolid toks s'.memo.val ∧
      ∀ rest acc, Eventually (fun n => SQ st (specSrc src) (specToks toks) n
        (.gather (.tok .Comma) (.ref N) :: rest) acc pos.val) .fail
  | .Err (.InvalidSyntax _) =>
      ∀ rest acc, Eventually (fun n => SQ st (specSrc src) (specToks toks) n
        (.gather (.tok .Comma) (.ref N) :: rest) acc pos.val) .error
  | .Err (.TooDeep _) =>
      ∀ rest acc, SQ st (specSrc src) (specToks toks) f
        (.gather (.tok .Comma) (.ref N) :: rest) acc pos.val = none
  | .Err .TooLarge => (viewOf s').Big

theorem kw_repeat_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (which : argument.KeywordItem) (g : RuleFn) (N : Spec.Rule)
    (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (pos : Usize) (he : EndsEof toks)
    (hfit : SeedsFit N seeds pos.val)
    (hg : ∀ src s pos x, argument.keyword_item src s pos x which = g src s pos x)
    (hS : RuleSpec st toks src N g y)
    (hshape : ∀ m p q v, Spec.run (Spec.grammar st) (specSrc src) (specToks toks) (m + 1) [] p N =
      some (.ok (.val (.node v)) q) →
      (Spec.kindAt (specToks toks) p = some .Star ∧ Spec.isStarred v = true) ∨
        (Spec.kindAt (specToks toks) p ≠ some .Star ∧ Spec.isKeyword v = true))
    (s : Parser) (q : argument.KeywordGather) (hpe : pos.val ≤ q.«end».val) (hq : KwSeqOk toks q)
    (hse : SolidEnd toks q.«end».val) (hgd : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    argument.repeat_keywords src s y which q ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ RepPostK st toks src seeds N f q [] s' r ⦄ := by
  unfold argument.repeat_keywords
  exact repeat_kw_loop_step st toks src seeds hr which (tokThen .Comma g) N y f pos
    (comma_keyword_item_eq which g hg)
    (fun e he' => tok_then_alt st toks src seeds .Comma N g e y f
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) he hf
      (SeedsFit.later hfit (by scalar_tac)) hS)
    hshape (toks.val.length - q.«end».val + 1) s q [] (by scalar_tac) hpe hq hse hgd hml hm hms

theorem kw_gather_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (which : argument.KeywordItem) (g : RuleFn) (N : Spec.Rule)
    (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (pos : Usize) (he : EndsEof toks)
    (hfit : SeedsFit N seeds pos.val) (hp : pos.val < toks.val.length)
    (hadv : Spec.Rule.advances N = true)
    (hg : ∀ src s pos x, argument.keyword_item src s pos x which = g src s pos x)
    (hS : RuleSpec st toks src N g y)
    (hshape : ∀ m p q v, Spec.run (Spec.grammar st) (specSrc src) (specToks toks) (m + 1) [] p N =
      some (.ok (.val (.node v)) q) →
      (Spec.kindAt (specToks toks) p = some .Star ∧ Spec.isStarred v = true) ∨
        (Spec.kindAt (specToks toks) p ≠ some .Star ∧ Spec.isKeyword v = true))
    (s : Parser) (hgd : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    argument.keyword_gather src s pos y which ⦃ r s' =>
      Good toks s' ∧ Grow s s' ∧ KGPost st toks src seeds N f pos s' r ⦄ := by
  unfold argument.keyword_gather
  simp only [hg]
  step with hS seeds s pos he hfit hgd hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAA := agree_of_agrees (agrees_fuel_le st _ _ N _ _ hf _ g6) (Q := fun _ _ => True)
    (fun _ _ _ => trivial)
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
      refine ⟨g1, g2, ?_⟩
      cases e with
      | InvalidSyntax o =>
        exact fun rest acc => gather_first_ev st src toks .Comma N pos.val rest acc .error .error hAA
          (fun n => rfl)
      | TooDeep o => exact fun rest acc => gather_first_none st src toks .Comma N pos.val f rest acc hAA
      | TooLarge => exact hAA
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      exact ⟨g1, g2, g5, g7, fun rest acc => gather_first_ev st src toks .Comma N pos.val rest acc .fail
        .fail hAA (fun n => rfl)⟩
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      have hev : Eventually (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val N)
          (.ok (.val (.node av)) first.«end».val) := ev_run hsa
      have hpl : pos.val ≤ (specToks toks).length := by
        simp only [specToks, List.length_map]
        exact Nat.le_of_lt hp
      have hlt : pos.val < first.«end».val := specAns_adv st _ _ N pos.val _ _ hadv hpl hsa
      obtain ⟨g31, g32, g33⟩ := g3
      obtain ⟨n0, hn0⟩ := hev
      have hsh := hshape n0 pos.val first.«end».val av (hn0 (n0 + 1) (Nat.le_succ _))
      step with add_first_content toks s1 pos first.«end» first.value hr g1 hp.le g32 av hsh hmv
        as ⟨q1, c1, c2, c3, c3l, c4⟩
      step with kw_repeat_step st toks src seeds hr which g N y f hf pos he hfit hg hS hshape s1 q1
        (by rw [c2]; exact g31) c1 (by unfold SolidEnd; rw [c2]; exact g4) g1 (by rw [g2.1]; exact hml) g5 g7
        as ⟨r2, s2, b1, b2, b3⟩
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          subst_vars
          refine ⟨b1, g2.trans b2, ?_⟩
          cases e with
          | InvalidSyntax o' =>
            simp only [RepPostK] at b3
            rw [c2] at b3
            exact fun rest acc => gatherR_error st src toks .Comma N pos.val _ _ rest acc ⟨n0, hn0⟩
              (giterAns_of_error st src toks .Comma N _ _ _ b3)
          | TooDeep o' =>
            simp only [RepPostK] at b3
            rw [c2] at b3
            exact fun rest acc => gatherR_none st src toks .Comma N pos.val _ f _ rest acc ⟨n0, hn0⟩
              (giterNone_of_none st src toks .Comma N f _ _ b3)
          | TooLarge => exact b3
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨d1, d2, d3, d4, d5, dl, ss, ks, ids, acc', d6, d6', d9, d7, d10, d11, d8⟩ := b3
        rw [c2] at d2 d8
        simp only [List.nil_append] at d8
        have hIter := giterAns_of_iterAns st src toks .Comma N _ _ (.val (.node av)) acc' _ d8
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (some _)›
        have hnodes : Spec.nodesOf (.val (.node av) :: acc'.map gUnwrap) = av :: Spec.seconds acc' := by
          simp only [Spec.nodesOf, collects_nodesOf d7]
        have hev' : Eventually (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val N)
            (.ok (.val (.node av)) first.«end».val) := ⟨n0, hn0⟩
        have hv : first.value.val < (viewOf s2).nodes.length :=
          Nat.lt_of_lt_of_le (means_lt hmv) b2.2.1.length_le
        refine ⟨b1, g2.trans b2, by scalar_tac, d1.1, rfl, d3, d4, d5, by rw [c2] at dl; scalar_tac, .val (.node av) :: acc'.map gUnwrap, ?_, ?_, ?_, ?_⟩
        · intro rest acc x hx
          exact gatherR_ok st src toks .Comma N pos.val _ _ _ _ rest acc hev' hIter hx
        · intro rest acc hn
          exact gather_then_none st src toks .Comma N pos.val _ f _ _ _ rest acc hev' hIter hn
        · rw [hnodes, d6, d6']
          have e1 : av :: Spec.seconds acc' = [av] ++ Spec.seconds acc' := rfl
          rw [e1]
          exact KSplit.append (c3.grow b2.2) d10
        · intro id hid
          rw [d6, d6'] at hid
          simp only [List.mem_append] at hid
          rcases hid with (hid | hid) | (hid | hid)
          · have := c4 id (List.mem_append_left _ hid)
            rw [this]
            exact hv
          · exact d11 id (List.mem_append_left _ hid)
          · have := c4 id (List.mem_append_right _ hid)
            rw [this]
            exact hv
          · exact d11 id (List.mem_append_right _ hid)

end seedbed_python.parser
