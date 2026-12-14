import Proofs.Parser.Block
import Proofs.Parser.KwLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def decItem : Spec.Peg Spec.Rule := .seq [.tok .At, .ref .named_expression, .tok .Newline]

def DecQ (e : Nat) (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId) : Prop :=
  ∃ v, t = .seq [.tok e, .val (.node v), .tok (hit.«end».val - 1)] ∧ Means nodes hit.value v ∧
    e < hit.«end».val

def DecPost (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (s' : Parser)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) : Prop :=
  HitOk toks pos s' r ∧ StmtEnd toks r ∧
    IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val) ∧
    Agree (fun n => cx st (specSrc src) (specToks toks) pos.val n decItem) f
      (DecQ pos.val (viewOf s')) (viewOf s').Big r

theorem dec_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos f f' : Nat)
    (hf : f ≤ f') (nodes : View) (hk0 : Spec.kindAt (specToks toks) pos = some .At)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} (e : error.ParseError)
    (a : Agrees st (specSrc src) (specToks toks) .named_expression (pos + 1) f' nodes (.Err e)) :
    Agree (fun n => cx st (specSrc src) (specToks toks) pos n decItem) f Q nodes.Big (.Err e) := by
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos n decItem) = fun n =>
      SQ st (specSrc src) (specToks toks) n [.tok .At, .ref .named_expression, .tok .Newline] [] pos := rfl
  rw [hF]
  cases e with
  | InvalidSyntax o =>
    exact ev_tok_yes st _ _ _ _ _ pos hk0 (ev_ref_error st _ _ .named_expression _ _ _ (ev_run a))
  | TooDeep o =>
    show SQ st (specSrc src) (specToks toks) f
      [.tok .At, .ref .named_expression, .tok .Newline] [] pos = none
    exact sq_tok_none st _ _ _ _ _ _ _ hk0
      (ev_ref_none st _ _ .named_expression _ _ _ _ (run_none_of_parseRule (parseRule_none_le st _ _ hf a)))
  | TooLarge => exact a

theorem decorator_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (he : EndsEof toks) (x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (pos : Usize)
    (hfit : SeedsFit .named_expression seeds (pos.val + 1))
    (hN : RuleSpec st toks src .named_expression expression.parse_named_expression x) :
    ∀ s, Good toks s → pos.val < toks.val.length → s.memo.val.length = toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
      MemoSolid toks s.memo.val →
      compound.decorator src s pos x ⦃ r s' =>
        Good toks s' ∧ Grow s s' ∧ DecPost st toks src seeds pos f s' r ⦄ := by
  intro s hg hp hml hm hms
  have ht := hg.1
  unfold compound.decorator
  step with at_kind_spec s pos .At
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b0, hb0⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hb0.mp hb
    have hk0 := kindAt_of_at toks s pos.val .At ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := hi
    step with hN seeds s i he (by rw [hi']; exact hfit) hg (by rw [hi']; exact hnext) hml hm hms
      as ⟨r1, s1, h1⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
    rw [hi'] at a6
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
        exact ⟨a1, a2, trivial, trivial, trivial, dec_err st toks src pos.val f _ hf _ hk0 _ a6⟩
    | Continue val =>
      simp only [unbranch] at hcf
      subst hcf
      cases val with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        refine ⟨a1, a2, trivial, trivial, ⟨a5, a7⟩, ?_⟩
        exact ev_tok_yes st _ _ _ _ _ pos.val hk0
          (ev_ref_fail st _ _ .named_expression _ _ _ (ev_run a6))
      | some hit =>
        simp only []
        obtain ⟨tv, hsa, hmv⟩ := a6
        obtain ⟨h1, h2, h3⟩ := a3
        step with at_kind_spec s1 hit.«end» .Newline
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hn1
          obtain ⟨hlt1, hkk1⟩ := hb1.mp hn1
          have hk1 := kindAt_of_at toks s1 hit.«end».val .Newline a1.1 hlt1 hkk1
          step as ⟨i1, hi1⟩
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (some _)›
          have hlt1' : hit.«end».val < toks.val.length := by rw [← a1.1]; exact hlt1
          have hkt : (toks.val[hit.«end».val]).kind = .Newline := by
            have := a1.1
            subst this
            exact hkk1
          refine ⟨a1, a2, ⟨by scalar_tac, by scalar_tac, h3⟩,
            ⟨by scalar_tac, by simp only [show i1.val - 1 = hit.«end».val by scalar_tac]; exact ⟨hlt1', by rw [hkt]; simp⟩⟩,
            ⟨a5, a7⟩, ⟨.seq [.tok pos.val, .val (.node tv), .tok hit.«end».val], ?_, ?_⟩⟩
          · dsimp only
            rw [hi1]
            exact ev_tok_yes st _ _ _ _ _ pos.val hk0 (ev_ref_ok st _ _ .named_expression _ _ _ _ _ (ev_run hsa)
              (ev_tok_yes st _ _ _ _ _ _ hk1 (eventually_const (fun n => rfl))))
          · refine ⟨tv, ?_, hmv, by scalar_tac⟩
            dsimp only
            rw [hi1]
            simp
        · rename_i hn1
          have hk1 := kindAt_of_not_at toks s1 hit.«end».val .Newline a1.1 (fun h => hn1 (hb1.mpr h))
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨a1, a2, trivial, trivial, ⟨a5, a7⟩, ev_tok_yes st _ _ _ _ _ pos.val hk0
            (ev_ref_ok st _ _ .named_expression _ _ _ _ _ (ev_run hsa) (ev_tok_no st _ _ _ _ _ _ hk1))⟩
  · rename_i hb
    have hk0 := kindAt_of_not_at toks s pos.val .At ht (fun h => hb (hb0.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, ev_tok_no st _ _ _ _ _ _ hk0⟩

end seedbed_python.parser
