import Proofs.Parser.WithStmtGlue
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def HeadHit (toks : alloc.vec.Vec token.Token) (q : Usize) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError → Prop
  | .Ok (some hit) => q.val < hit.«end».val ∧ NotEof toks hit.«end».val
  | .Ok none => True
  | .Err _ => True

def ParAgree (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (q f : Nat) (nodes : View) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError → Prop
  | .Ok none => ∀ rest acc, Eventually (fun n => SQ st src toks n (parHead rest) acc q) .fail
  | .Ok (some hit) => ∃ (a1 a2 a3 : Nat) (o : Spec.PTree Spec.Value) (L : List (Spec.PTree Spec.Value)),
      MeansAll nodes hit.value.val (Spec.nodesOf L) ∧
      (∀ rest acc x,
        Eventually (fun n => SQ st src toks n rest (acc ++ [.tok a1, .list L, o, .tok a2, .tok a3])
          hit.«end».val) x →
        Eventually (fun n => SQ st src toks n (parHead rest) acc q) x) ∧
      (∀ rest acc, SQ st src toks f rest (acc ++ [.tok a1, .list L, o, .tok a2, .tok a3]) hit.«end».val = none →
        SQ st src toks f (parHead rest) acc q = none)
  | .Err (.InvalidSyntax _) => ∀ rest acc, Eventually (fun n => SQ st src toks n (parHead rest) acc q) .error
  | .Err (.TooDeep _) => ∀ rest acc, SQ st src toks f (parHead rest) acc q = none
  | .Err .TooLarge => nodes.Big

def PlAgree (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (q f : Nat) (nodes : View) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError → Prop
  | .Ok none => ∀ rest acc, Eventually (fun n => SQ st src toks n (plHead rest) acc q) .fail
  | .Ok (some hit) => ∃ (a3 : Nat) (L : List (Spec.PTree Spec.Value)),
      MeansAll nodes hit.value.val (Spec.nodesOf L) ∧
      (∀ rest acc x,
        Eventually (fun n => SQ st src toks n rest (acc ++ [.list L, .tok a3]) hit.«end».val) x →
        Eventually (fun n => SQ st src toks n (plHead rest) acc q) x) ∧
      (∀ rest acc, SQ st src toks f rest (acc ++ [.list L, .tok a3]) hit.«end».val = none →
        SQ st src toks f (plHead rest) acc q = none)
  | .Err (.InvalidSyntax _) => ∀ rest acc, Eventually (fun n => SQ st src toks n (plHead rest) acc q) .error
  | .Err (.TooDeep _) => ∀ rest acc, SQ st src toks f (plHead rest) acc q = none
  | .Err .TooLarge => nodes.Big

def parTail (state1 : Parser) (items : Hit (alloc.vec.Vec tree.NodeId)) (close : Usize) :
    Result (core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError × Parser) := do
  let b2 ← parser.«at» state1 close token.TokenKind.Rpar
  if b2 then
    let i1 ← close + 1#usize
    let b3 ← parser.«at» state1 i1 token.TokenKind.Colon
    if b3 then
      let i2 ← close + 2#usize
      let r1 ← parser.matched items.value i2
      ok (r1, state1)
    else
      let r1 ← parser.no_match (alloc.vec.Vec tree.NodeId)
      ok (r1, state1)
  else
    let r1 ← parser.no_match (alloc.vec.Vec tree.NodeId)
    ok (r1, state1)

theorem par_tail_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (he : EndsEof toks) (f : Nat) (q : Usize) (s1 : Parser) (hg1 : Good toks s1)
    (items : Hit (alloc.vec.Vec tree.NodeId)) (close : Usize)
    (hk' : Spec.kindAt (specToks toks) q.val = some .Lpar) (hq : q.val + 1 < items.«end».val)
    (hel : items.«end».val ≤ toks.val.length) (hse : SolidEnd toks items.«end».val)
    (hform : (close.val = items.«end».val + 1 ∧ ∃ h : items.«end».val < s1.tokens.val.length,
        (s1.tokens.val[items.«end».val]).kind = .Comma) ∨
      (close = items.«end» ∧ ¬∃ h : items.«end».val < s1.tokens.val.length,
        (s1.tokens.val[items.«end».val]).kind = .Comma))
    (L : List (Spec.PTree Spec.Value)) (hmL : MeansAll (viewOf s1) items.value.val (Spec.nodesOf L))
    (hI : ∀ rest acc x,
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list L]) items.«end».val) x →
      Eventually (fun n => SQ st (specSrc src) (specToks toks) n (withG :: rest) acc (q.val + 1)) x)
    (hIn : ∀ rest acc,
      SQ st (specSrc src) (specToks toks) f rest (acc ++ [.list L]) items.«end».val = none →
      SQ st (specSrc src) (specToks toks) f (withG :: rest) acc (q.val + 1) = none) :
    parTail s1 items close ⦃ r s' => s' = s1 ∧ (∃ x, r = .Ok x) ∧ HeadHit toks q r ∧
      ParAgree st (specSrc src) (specToks toks) q.val f (viewOf s1) r ⦄ := by
  have ht := hg1.1
  obtain ⟨c1, c2, c3, c4⟩ := optional_comma_post toks s1 he ht items.«end» close hse hel hform
  have c4' : (Spec.kindAt (specToks toks) items.«end».val = some .Comma ∧ close.val = items.«end».val + 1) ∨
      (Spec.kindAt (specToks toks) items.«end».val ≠ some .Comma ∧ close.val = items.«end».val) := by
    rcases c4 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr ⟨a, by rw [b]⟩
  unfold parTail
  step with at_kind_spec s1 close .Rpar (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨b2, hb2⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hb2.mp hb
    have hkR := kindAt_of_at toks s1 close.val .Rpar ht hlt hkk
    have hn1 := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i1, hi1⟩
    have hi1' : i1.val = close.val + 1 := hi1
    step with at_kind_spec s1 i1 .Colon (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      as ⟨b3, hb3⟩
    split
    · rename_i hb'
      obtain ⟨hlt3, hkk3⟩ := hb3.mp hb'
      have hkC := kindAt_of_at toks s1 i1.val .Colon ht hlt3 hkk3
      rw [hi1'] at hkC
      have hn2 := next_lt_at he ht hlt3 hkk3 (by simp)
      step as ⟨i2, hi2⟩
      have hi2' : i2.val = close.val + 1 + 1 := by scalar_tac
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (some _)›
      obtain ⟨o, hP, hPn⟩ := par_full st src toks f q.val items.«end».val close.val L hk' hI hIn c4' hkR hkC
      refine ⟨⟨_, rfl⟩, ⟨by scalar_tac, ?_⟩, q.val, close.val, close.val + 1, o, L, hmL, ?_, ?_⟩
      · have e1 : i2.val - 1 = i1.val := by scalar_tac
        refine ⟨by scalar_tac, ?_⟩
        rw [e1]
        subst ht
        exact ⟨hlt3, by simp [hkk3]⟩
      · simpa only [hi2'] using hP
      · simpa only [hi2'] using hPn
    · rename_i hb'
      have hnC := kindAt_of_not_at toks s1 i1.val .Colon ht (fun h => hb' (hb3.mpr h))
      rw [hi1'] at hnC
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
      exact ⟨⟨_, rfl⟩, trivial,
        fun rest acc => par_fail_C st src toks f q.val items.«end».val close.val L hk' hI hIn c4' hkR hnC rest acc⟩
  · rename_i hb
    have hnR := kindAt_of_not_at toks s1 close.val .Rpar ht (fun h => hb (hb2.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
    exact ⟨⟨_, rfl⟩, trivial,
      fun rest acc => par_fail_R st src toks f q.val items.«end».val close.val L hk' hI hIn c4' hnR rest acc⟩

theorem par_head_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (he : EndsEof toks) (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (q : Usize)
    (hfit : SeedsFit .with_item seeds (q.val + 1)) (hp : q.val < toks.val.length)
    (hW : RuleSpec st toks src .with_item compound.parse_with_item y)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    compound.with_parenthesised_head src s q y ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HeadHit toks q r ∧
      IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
        MemoSolid toks s'.memo.val) ∧
      ParAgree st (specSrc src) (specToks toks) q.val f (viewOf s') r ⦄ := by
  have ht := hg.1
  unfold compound.with_parenthesised_head
  step with at_kind_spec s q .Lpar (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s q.val .Lpar ht hlt hkk
    have hn := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = q.val + 1 := hi
    step with with_items_spec st toks src seeds hr he y f hf i (by rw [hi']; exact hfit) (by scalar_tac) hW
      s hg hml hm hms as ⟨r1, s1, g1, g2, g3, g4, g5⟩
    rw [hi'] at g5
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
        refine ⟨g1, g2, trivial, trivial, ?_⟩
        cases e with
        | InvalidSyntax o => exact fun rest acc => ev_tok_yes st _ _ .Lpar _ acc q.val hk' (g5 _ _)
        | TooDeep o =>
          exact fun rest acc => by
            unfold parHead
            rw [SQ_tok]
            simp only [hk', ↓reduceIte]
            exact g5 _ _
        | TooLarge => exact g5
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step*
        subst_vars
        exact ⟨g1, g2, trivial, ⟨g4.1, g4.2⟩, fun rest acc => ev_tok_yes st _ _ .Lpar _ acc q.val hk' (g5 _ _)⟩
      | some items =>
        simp only []
        obtain ⟨gh1, gh2, gh3⟩ := g3
        obtain ⟨L, hmL, hI, hIn⟩ := g5
        step with at_kind_spec s1 items.«end» .Comma (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
          as ⟨b1, hb1⟩
        have key : ∀ close : Usize,
            ((close.val = items.«end».val + 1 ∧ ∃ h : items.«end».val < s1.tokens.val.length,
              (s1.tokens.val[items.«end».val]).kind = .Comma) ∨
            (close = items.«end» ∧ ¬∃ h : items.«end».val < s1.tokens.val.length,
              (s1.tokens.val[items.«end».val]).kind = .Comma)) →
            parTail s1 items close ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HeadHit toks q r ∧
              IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
                MemoSolid toks s'.memo.val) ∧
              ParAgree st (specSrc src) (specToks toks) q.val f (viewOf s') r ⦄ := by
          intro close hform
          refine WP.spec_mono (par_tail_spec st toks src he f q s1 g1 items close hk' (by scalar_tac)
            gh2 gh3 hform L hmL hI hIn) ?_
          rintro ⟨r, s'⟩ ⟨rfl, ⟨x, rfl⟩, hh, ha⟩
          exact ⟨g1, g2, hh, g4, ha⟩
        split
        · rename_i hbc
          step as ⟨close, hc⟩
          exact key close (Or.inl ⟨hc, hb1.mp hbc⟩)
        · rename_i hbc
          simp only [bind_ok]
          exact key items.«end» (Or.inr ⟨rfl, fun h => hbc (hb1.mpr h)⟩)
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
    exact ⟨hg, Grow.refl _, trivial, ⟨hm, hms⟩,
      fun rest acc => ev_tok_no st _ _ .Lpar _ acc q.val (kindAt_of_not_at toks s q.val .Lpar ht
        (fun h => hb (hbb.mpr h)))⟩

end seedbed_python.parser
