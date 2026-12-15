import Proofs.Parser.LiteralSignedReal
import Proofs.Parser.TypeParamFinish
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem number_kind_iff (k' : token.TokenKind) :
    k'.read_discriminant = token.TokenKind.Number.read_discriminant ↔ k' = .Number := by
  cases k' <;> simp [token.TokenKind.read_discriminant]

theorem signed_finish (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos e : Usize) (f : Nat) (hr : Room toks) (s s2 : Parser)
    (kind : tree.NodeKind) (k : Nat) (nvf : Spec.Span → Spec.Node)
    (F : Nat → Option (Spec.Res Spec.Value)) (t : Spec.PTree Spec.Value)
    (hg2 : Good toks s2) (hgr : Grow s s2)
    (hmem : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val)
    (hms : MemoSolid toks s2.memo.val)
    (hlt : pos.val < e.val) (hle : e.val ≤ toks.val.length) (hel : e.val - 1 < toks.val.length)
    (hsol : Spec.isLayoutKind (toks.val[e.val - 1]).kind = false)
    (hmeans : ∀ id range, id.val = (viewOf s2).nodes.length →
      Means ((viewOf s2).push ⟨kind, range⟩) id (nvf (specSpan range)))
    (hev : Eventually F (.ok t e.val))
    (hact : (Spec.grammar st).action (specSrc src) (specToks toks) .signed_number pos.val e.val
      (.alt k t) = .node (nvf (Spec.extra (specToks toks) pos.val e.val))) :
    action.finish s2 kind pos e ⦃ r4 s4 => AltPost st toks src seeds pos F f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .signed_number pos.val nodes (.alt k t) hit)
      s r4 s4 ⦄ := by
  have hpl : pos.val < toks.val.length := by scalar_tac
  step with finish_range toks s2 kind pos e hg2 hr hlt hle as ⟨r4, s4, f1, f2, f3, f4⟩
  rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl', hel', hn⟩
  · exact ⟨f1, hgr.trans f2, trivial, trivial, trivial, hlen⟩
  · refine ⟨f1, hgr.trans f2, ⟨by scalar_tac, hle, by rw [viewOf_nodes hn]; simp [hid]⟩,
      ⟨by scalar_tac, hel, hsol⟩,
      ⟨by rw [f3]; exact MemoCorrect.grow hmem f2.2, by rw [f3]; exact hms⟩,
      t, hev, ⟨nvf (Spec.extra (specToks toks) pos.val e.val), hact, ?_⟩⟩
    rw [extra_range toks pos.val e.val hpl hel (by scalar_tac) hsol, hn]
    exact hmeans id _ hid

def negNumberBody : RuleFn := fun src s pos _ => pattern.negated_number src s pos

def negSeq : Spec.Peg Spec.Rule := .seq [.tok .Minus, .tok .Number]

theorem neg_number_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hr : Room toks) :
    AltSpec st toks src seeds pos negNumberBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n negSeq) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .signed_number pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold negNumberBody pattern.negated_number
  step with at_kind_spec s pos .Minus minus_kind as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk0 := kindAt_of_at toks s pos.val .Minus ht hlt hkk
    step as ⟨i, hi⟩
    step with at_kind_spec s i .Number number_kind_iff as ⟨b1, hb1⟩
    split
    · rename_i hb2
      obtain ⟨hlt1, hkk1⟩ := hb1.mp hb2
      have hk1 := kindAt_of_at toks s i.val .Number ht hlt1 hkk1
      have hi' : i.val = pos.val + 1 := by scalar_tac
      have hp1 : i.val < toks.val.length := by rw [← ht]; exact hlt1
      have hnp : action.add_number src s i ⦃ r s' => ProdPost toks (fun sp => .constant .Number sp) i hp1 s r s' ⦄ :=
        num_prod toks hr src s i hp1 hg
      step with hnp as ⟨r1, s1, p1, p2, p3, p4⟩
      rcases p4 with ⟨rfl, hbig⟩ | ⟨id, e, rfl, he, hid, hmv⟩
      · step as ⟨cf, hcf⟩
        simp only [unbranch] at hcf
        cases cf with
        | Continue v => cases hcf
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err err =>
            simp only [core.result.Result.Err.injEq] at hcf
            subst hcf
            step*
            subst_vars
            exact ⟨p1, p2, trivial, trivial, trivial, hbig⟩
      · step as ⟨cf, hcf⟩
        simp only [unbranch] at hcf
        cases cf with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err err => cases hcf
        | Continue val =>
          simp only [core.result.Result.Ok.injEq] at hcf
          subst hcf
          simp only []
          unfold pattern.negate
          have hkk1' : (toks.val[i.val]'hp1).kind = .Number := by simpa only [ht] using hkk1
          have hk1' : Spec.kindAt (specToks toks) (pos.val + 1) = some .Number := by rw [← hi']; exact hk1
          have hnm : Spec.tokSpan (specToks toks) i.val = specSpan (toks.val[i.val]'hp1).range :=
            tokSpan_spec toks i.val hp1
          have he1 : e.val - 1 = i.val := by scalar_tac
          refine signed_finish st toks src seeds pos e f hr s s1
            (.Expr (.UnaryOp .USub id)) 1
            (fun sp => .unaryOp .USub (.constant .Number (Spec.tokSpan (specToks toks) i.val)) sp)
            (fun n => cx st (specSrc src) (specToks toks) pos.val n negSeq) (.seq [.tok pos.val, .tok i.val])
            p1 p2 (by rw [p3]; exact MemoCorrect.grow hm p2.2) (by rw [p3]; exact hms) (by scalar_tac) (by rw [← ht]; scalar_tac)
            (by scalar_tac) (by simp only [he1, hkk1', Spec.isLayoutKind]) ?_ ?_ ?_
          · intro id' range hid'
            rw [hnm]
            exact unary_means _ _ _ _ _ _ hid' hmv
          · exact eventually_const (fun n => by simp [cx, negSeq, Spec.exec, Spec.execSeq, Spec.Peg.isCut, hk0, hk1']; scalar_tac)
          · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
              Spec.signedNumberAction]
    · rename_i hb2
      have hk1 := kindAt_of_not_at toks s i.val .Number ht (fun h => hb2 (hb1.mpr h))
      have hk1' : Spec.kindAt (specToks toks) (pos.val + 1) ≠ some .Number := by rw [← hi]; exact hk1
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
        eventually_const (fun n => by simp [cx, negSeq, Spec.exec, Spec.execSeq, Spec.Peg.isCut, hk0, hk1'])⟩
  · rename_i hb
    have hk0 := kindAt_of_not_at toks s pos.val .Minus ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
      eventually_const (fun n => by simp [cx, negSeq, Spec.exec, Spec.execSeq, Spec.Peg.isCut, hk0])⟩

def signedNumberBody : RuleFn := tokElse .Number numProd negNumberBody

theorem parse_signed_number_eq : pattern.parse_signed_number = viaDescend signedNumberBody := by
  funext src s pos x
  unfold pattern.parse_signed_number viaDescend signedNumberBody tokElse negNumberBody
  rfl

theorem signed_number_body (st : Spec.Stubs) : (Spec.grammar st).body .signed_number =
    .choice ([.seq [.tok .Number]] ++ [negSeq]) := rfl

theorem signed_number_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .signed_number = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem signed_number_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) : RawSpec st toks src .signed_number signedNumberBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold signedNumberBody
  have c0 := tok_else_spec st toks src seeds pos x .Number number_kind_iff (by simp [Spec.isLayoutKind])
    numProd _ _ _ ((x.val + 1) / 2 - 1) 0 (ActQ st (specSrc src) (specToks toks) .signed_number pos.val) hr hp
    (fun nodes hit he' hk hm' => ⟨_, by
      simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.signedNumberAction,
        tokSpan_spec toks pos.val hp], hm'⟩)
    (num_prod toks)
    (last_spec st toks src seeds pos x _ _ _ 1 _ (neg_number_alt st toks src seeds pos x _ hr))
  refine raw_of_alt st toks src seeds .signed_number _ x pos s _ (fun n => ?_) hg hml hm hms c0
  rw [chain_run st _ _ .signed_number pos.val [.seq [.tok .Number]] negSeq (signed_number_not_leftRec st)
    (signed_number_body st) n]
  rfl

theorem parse_signed_number_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks) :
    RuleSpec st toks src .signed_number pattern.parse_signed_number b := by
  rw [parse_signed_number_eq]
  exact desc_rule_step st toks src .signed_number signedNumberBody b
    (fun c _ => signed_number_raw_step st toks src hr c)

end seedbed_python.parser
