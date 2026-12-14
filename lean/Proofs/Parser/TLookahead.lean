import Proofs.Parser.StarTwsaSubSpec
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def gLook : PairFnT Unit := fun _src s pos _ => do
  let b ← parser.«at» s pos token.TokenKind.Lpar
  if b
  then
    let i ← pos + 1#usize
    let r1 ← parser.matched () i
    ok (r1, s)
  else
    let b1 ← parser.«at» s pos token.TokenKind.Lsqb
    if b1
    then
      let i ← pos + 1#usize
      let r1 ← parser.matched () i
      ok (r1, s)
    else
      let b2 ← parser.«at» s pos token.TokenKind.Dot
      if b2
      then
        let i ← pos + 1#usize
        let r1 ← parser.matched () i
        ok (r1, s)
      else
        let r1 ← parser.no_match Unit
        ok (r1, s)

theorem parse_t_lookahead_eq : target.parse_t_lookahead = viaDescendG gLook := by
  funext src s pos x
  unfold target.parse_t_lookahead viaDescendG gLook
  rfl

def lookAlts : List (Spec.Peg Spec.Rule) := [.seq [.tok .Lpar], .seq [.tok .Lsqb]]

def lookLast : Spec.Peg Spec.Rule := .seq [.tok .Dot]

theorem look_chain (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat) :
    Spec.run (Spec.grammar st) src toks (n + 1) [] p .t_lookahead =
      (chainTo (lookAlts.map (cx st src toks p n)) 0 (cx st src toks p n lookLast)).map
        (Spec.ruleRes (Spec.grammar st) src toks .t_lookahead p) :=
  chain_run st src toks .t_lookahead p lookAlts lookLast
    (by simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive])
    rfl n

theorem look_action (st : Spec.Stubs) (src : List Nat) (tk : List Spec.Tok) (p q : Nat)
    (t : Spec.PTree Spec.Value) :
    (Spec.grammar st).action src tk .t_lookahead p q t = Spec.Value.none := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction]

theorem look_hit (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos i : Usize) (s : Parser) (φ : Nat) (hg : Good toks s)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) (hi : i.val = pos.val + 1) (hlt : pos.val < toks.val.length)
    (hnl : Spec.isLayoutKind (toks.val[pos.val]'hlt).kind = false) (j : Nat)
    (hev : Eventually (fun n => chainTo (lookAlts.map (cx st (specSrc src) (specToks toks) pos.val n)) 0
      (cx st (specSrc src) (specToks toks) pos.val n lookLast)) (.ok (.alt j (.seq [.tok pos.val])) i.val)) :
    PostG st toks src seeds .t_lookahead pos φ s (.Ok (some (⟨(), i⟩ : Hit Unit))) s := by
  refine ⟨hg, Grow.refl _, ⟨by scalar_tac, by scalar_tac, trivial⟩,
    ⟨by scalar_tac, by scalar_tac, ?_⟩, hm, ?_, hms⟩
  · have : i.val - 1 = pos.val := by scalar_tac
    simp only [this]
    exact hnl
  · refine agreesG_of_chain st (specSrc src) (specToks toks) .t_lookahead pos.val _
      (fun n => look_chain st _ _ _ n) (viewOf s) φ φ (Nat.le_succ _) _ ?_
    exact ⟨_, hev, Spec.Value.none, look_action st _ _ _ _ _, rfl⟩

theorem look_miss (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (s : Parser) (φ : Nat) (hg : Good toks s)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val)
    (hev : Eventually (fun n => chainTo (lookAlts.map (cx st (specSrc src) (specToks toks) pos.val n)) 0
      (cx st (specSrc src) (specToks toks) pos.val n lookLast)) .fail) :
    PostG st toks src seeds .t_lookahead pos φ s (.Ok (none : Option (Hit Unit))) s := by
  refine ⟨hg, Grow.refl _, trivial, trivial, hm, ?_, hms⟩
  exact agreesG_of_chain st (specSrc src) (specToks toks) .t_lookahead pos.val _
    (fun n => look_chain st _ _ _ n) (viewOf s) φ φ (Nat.le_succ _) _ hev

theorem look_raw (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (x : Usize) :
    RawSpecG st toks src .t_lookahead gLook x := by
  intro seeds s pos he hfit hg hp hml hm hms
  have ht := hg.1
  unfold gLook
  step with at_kind_spec s pos .Lpar
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Lpar ht hlt hk
    have hlt' : pos.val < toks.val.length := by rw [← ht]; exact hlt
    step as ⟨i, hi⟩
    step*
    obtain rfl := ‹_ = core.result.Result.Ok _›
    refine look_hit st toks src seeds pos i s _ hg hm hms hi hlt' ?_ 0 ?_
    · have : (toks.val[pos.val]'hlt').kind = .Lpar := by simp only [← ht]; exact hk
      rw [this]; rfl
    · exact eventually_const (fun n => by
        simp [lookAlts, lookLast, cx_seq, SQ_tok, SQ_nil, hk', chainTo, chooseNext, hi])
  · rename_i hb
    have hn1 := kindAt_of_not_at toks s pos.val .Lpar ht (fun h => hb (hbb.mpr h))
    step with at_kind_spec s pos .Lsqb
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb1, hbb1⟩
    split
    · rename_i hb1
      obtain ⟨hlt, hk⟩ := hbb1.mp hb1
      have hk' := kindAt_of_at toks s pos.val .Lsqb ht hlt hk
      have hlt' : pos.val < toks.val.length := by rw [← ht]; exact hlt
      step as ⟨i, hi⟩
      step*
      obtain rfl := ‹_ = core.result.Result.Ok _›
      refine look_hit st toks src seeds pos i s _ hg hm hms hi hlt' ?_ 1 ?_
      · have : (toks.val[pos.val]'hlt').kind = .Lsqb := by simp only [← ht]; exact hk
        rw [this]; rfl
      · exact eventually_const (fun n => by
          simp [lookAlts, lookLast, cx_seq, SQ_tok, SQ_nil, hk', chainTo, chooseNext, hi])
    · rename_i hb1
      have hn2 := kindAt_of_not_at toks s pos.val .Lsqb ht (fun h => hb1 (hbb1.mpr h))
      step with at_kind_spec s pos .Dot
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb2, hbb2⟩
      split
      · rename_i hb2
        obtain ⟨hlt, hk⟩ := hbb2.mp hb2
        have hk' := kindAt_of_at toks s pos.val .Dot ht hlt hk
        have hlt' : pos.val < toks.val.length := by rw [← ht]; exact hlt
        step as ⟨i, hi⟩
        step*
        obtain rfl := ‹_ = core.result.Result.Ok _›
        refine look_hit st toks src seeds pos i s _ hg hm hms hi hlt' ?_ 2 ?_
        · have : (toks.val[pos.val]'hlt').kind = .Dot := by simp only [← ht]; exact hk
          rw [this]; rfl
        · exact eventually_const (fun n => by
            simp [lookAlts, lookLast, cx_seq, SQ_tok, SQ_nil, hk', chainTo, chooseNext, hi])
      · rename_i hb2
        have hn3 := kindAt_of_not_at toks s pos.val .Dot ht (fun h => hb2 (hbb2.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok _›
        exact look_miss st toks src seeds pos s _ hg hm hms (eventually_const (fun n => by
          simp [lookAlts, lookLast, cx_seq, SQ_tok, hn1, hn2, hn3, chainTo, chooseNext]))

theorem parse_t_lookahead_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) :
    SpecG st toks src .t_lookahead target.parse_t_lookahead b := by
  rw [parse_t_lookahead_eq]
  exact desc_g_step st toks src .t_lookahead gLook b (fun c _ => look_raw st toks src c)

end seedbed_python.parser
