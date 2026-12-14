import Proofs.Parser.ExceptNamed
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev ClauseFn := Slice U8 → Parser → Usize → Usize → Usize →
  Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser)

def exceptPlain (c : ClauseFn) : RuleFn := fun source state pos budget => do
  let b ← parser.«at» state pos token.TokenKind.KwExcept
  if b
  then
    let i ← pos + 1#usize
    c source state pos budget i
  else let r ← no_match tree.NodeId
       ok (r, state)

def exceptTwo (k2 : token.TokenKind) (c : ClauseFn) : RuleFn := fun source state pos budget => do
  let b ← parser.«at» state pos token.TokenKind.KwExcept
  if b
  then
    let i ← pos + 1#usize
    let b1 ← parser.«at» state i k2
    if b1
    then
      let i1 ← pos + 2#usize
      c source state pos budget i1
    else let r ← no_match tree.NodeId
         ok (r, state)
  else let r ← no_match tree.NodeId
       ok (r, state)

def bareClause : ClauseFn := fun source state pos budget q =>
  compound.handler_body source state pos budget (none, none, q)

theorem except_type_eq : compound.except_type = exceptPlain compound.type_clause := by
  funext source state pos budget
  unfold compound.except_type exceptPlain
  rfl

theorem except_named_eq : compound.except_named = exceptPlain compound.named_clause := by
  funext source state pos budget
  unfold compound.except_named exceptPlain
  rfl

theorem except_types_eq : compound.except_types = exceptPlain compound.types_clause := by
  funext source state pos budget
  unfold compound.except_types exceptPlain
  rfl

theorem except_bare_eq : compound.except_bare = exceptTwo .Colon bareClause := by
  funext source state pos budget
  unfold compound.except_bare exceptTwo bareClause
  rfl

theorem except_star_type_eq : compound.except_star_type = exceptTwo .Star compound.type_clause := by
  funext source state pos budget
  unfold compound.except_star_type exceptTwo
  rfl

theorem except_star_named_eq : compound.except_star_named = exceptTwo .Star compound.named_clause := by
  funext source state pos budget
  unfold compound.except_star_named exceptTwo
  rfl

theorem except_star_types_eq : compound.except_star_types = exceptTwo .Star compound.types_clause := by
  funext source state pos budget
  unfold compound.except_star_types exceptTwo
  rfl

theorem plain_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (he : EndsEof toks) (pos x : Usize) (f : Nat) (c : ClauseFn)
    (items : List (Spec.Peg Spec.Rule))
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (hcl : ∀ s, Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val → ∀ q : Usize, q.val = pos.val + 1 → q.val < toks.val.length →
      c src s pos x q ⦃ r s' => AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n items [.tok pos.val] q.val) f Q s r s' ⦄) :
    AltSpecS st toks src seeds pos (exceptPlain c) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq (.tok .KwExcept :: items))) f Q := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold exceptPlain
  step with at_kind_spec s pos .KwExcept
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .KwExcept ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    step with hcl s hg hml hm hms i hi (by rw [hi]; exact hnext) as ⟨r, s', hh⟩
    refine AltPostS.lift (Grow.refl _) hh (fun hA => ?_)
    show Agree (fun n => SQ st (specSrc src) (specToks toks) n (.tok .KwExcept :: items) [] pos.val) _ _ _ _
    refine lift_tok st _ _ .KwExcept _ _ pos.val f hk' ?_
    simpa [hi] using hA
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .KwExcept ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx_seq, SQ_tok, hk'])⟩

theorem two_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (he : EndsEof toks) (pos x : Usize) (f : Nat) (k2 : token.TokenKind)
    (hk2 : ∀ k', k'.read_discriminant = k2.read_discriminant ↔ k' = k2) (hk2e : k2 ≠ .EndOfFile)
    (c : ClauseFn) (items : List (Spec.Peg Spec.Rule))
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (hcl : ∀ s, Good toks s → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val → ∀ q : Usize, q.val = pos.val + 2 → q.val < toks.val.length →
      c src s pos x q ⦃ r s' => AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n items [.tok pos.val, .tok (pos.val + 1)] q.val)
        f Q s r s' ⦄) :
    AltSpecS st toks src seeds pos (exceptTwo k2 c) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n
        (.seq (.tok .KwExcept :: .tok k2 :: items))) f Q := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold exceptTwo
  step with at_kind_spec s pos .KwExcept
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .KwExcept ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    step with at_kind_spec s i k2 hk2 as ⟨b1, hb1⟩
    split
    · rename_i hb'
      obtain ⟨hlt1, hkk1⟩ := hb1.mp hb'
      have hk1 := kindAt_of_at toks s i.val k2 ht hlt1 hkk1
      have hnext1 := next_lt_at he ht hlt1 hkk1 hk2e
      step as ⟨i1, hi1⟩
      step with hcl s hg hml hm hms i1 hi1 (by scalar_tac) as ⟨r, s', hh⟩
      refine AltPostS.lift (Grow.refl _) hh (fun hA => ?_)
      show Agree (fun n => SQ st (specSrc src) (specToks toks) n (.tok .KwExcept :: .tok k2 :: items) [] pos.val)
        _ _ _ _
      refine lift_tok st _ _ .KwExcept _ _ pos.val f hk' ?_
      refine lift_tok st _ _ k2 _ _ (pos.val + 1) f (by rw [← hi]; exact hk1) ?_
      simpa [hi1] using hA
    · rename_i hb'
      have hk1 := kindAt_of_not_at toks s i.val k2 ht (fun h => hb' (hb1.mpr h))
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
        simp [cx_seq, SQ_tok, hk', show pos.val + 1 = i.val from hi.symm, hk1])⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .KwExcept ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx_seq, SQ_tok, hk'])⟩

end seedbed_python.parser
