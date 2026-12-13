import Proofs.Parser.Ahead
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def altChain : List (RuleFn × Spec.Peg Spec.Rule) → RuleFn × Spec.Peg Spec.Rule → RuleFn
  | [], l => l.1
  | a :: rest, l => orElse a.1 (altChain rest l)

def AltsOk (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) :
    List (RuleFn × Spec.Peg Spec.Rule) → Nat → Prop
  | [], _ => True
  | a :: rest, i =>
    AltSpec st toks src seeds pos a.1 x (fun n => cx st (specSrc src) (specToks toks) pos.val n a.2) f
      (fun nodes t hit => Q nodes (.alt i t) hit) ∧ AltsOk st toks src seeds pos x f Q rest (i + 1)

theorem altChain_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (last : RuleFn × Spec.Peg Spec.Rule) :
    ∀ (l : List (RuleFn × Spec.Peg Spec.Rule)) (i : Nat), AltsOk st toks src seeds pos x f Q l i →
      AltSpec st toks src seeds pos last.1 x (fun n => cx st (specSrc src) (specToks toks) pos.val n last.2) f
        (fun nodes t hit => Q nodes (.alt (i + l.length) t) hit) →
      AltSpec st toks src seeds pos (altChain l last) x
        (fun n => chainTo (l.map (fun a => cx st (specSrc src) (specToks toks) pos.val n a.2)) i
          (cx st (specSrc src) (specToks toks) pos.val n last.2)) f Q := by
  intro l
  induction l with
  | nil =>
    intro i _ hlast
    exact last_spec st toks src seeds pos x last.1 _ f i Q hlast
  | cons a rest ih =>
    intro i hl hlast
    obtain ⟨h0, h1⟩ := hl
    exact orElse_spec st toks src seeds pos x a.1 (altChain rest last) _ _ f i Q
      (cx_mono st (specSrc src) (specToks toks) pos.val a.2) h0
      (ih (i + 1) h1 (by simpa [Nat.add_assoc, Nat.add_comm 1] using hlast))

def guardPFn (G : Slice U8 → Parser → Usize → Result Bool) (g : RuleFn) : RuleFn := fun src s pos x => do
  let b ← G src s pos
  if b then g src s pos x else do
    let r ← no_match tree.NodeId
    ok (r, s)

theorem guard_pred_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (G : Slice U8 → Parser → Usize → Result Bool) (e X : Spec.Peg Spec.Rule) (g : RuleFn) (f : Nat)
    {Q' : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (hG : ∀ s, Good toks s → G src s pos ⦃ b =>
      (b = true ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n (.ahead e) = some (.ok .empty pos.val)) ∨
      (b = false ∧ ∀ n, cx st (specSrc src) (specToks toks) pos.val n (.ahead e) = some .fail) ⦄)
    (hX : AltSpec st toks src seeds pos g x (fun n => cx st (specSrc src) (specToks toks) pos.val n X) f Q') :
    AltSpec st toks src seeds pos (guardPFn G g) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.ahead e, X])) f
      (fun nodes t hit => ∃ t', t = .seq [.empty, t'] ∧ Q' nodes t' hit) := by
  intro s hg hml hm hms
  unfold guardPFn
  step with hG s hg as ⟨bb, hbb⟩
  split
  · rename_i hb
    have hP : ∀ n, cx st (specSrc src) (specToks toks) pos.val n (.ahead e) = some (.ok .empty pos.val) := by
      rcases hbb with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · simp [h] at hb
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (.seq [.ahead e, X])) =
        fun n => (cx st (specSrc src) (specToks toks) pos.val n X).bind
          (tailRes (fun t => .seq [.empty, t])) :=
      funext (fun n => ahead_true st _ _ _ _ pos.val n (hP n))
    rw [hF]
    exact (AltSpec.tail st toks src seeds pos g x _ f (fun t => .seq [.empty, t])
      (fun nodes t hit h => ⟨t, rfl, h⟩) hX) s hg hml hm hms
  · rename_i hb
    have hP : ∀ n, cx st (specSrc src) (specToks toks) pos.val n (.ahead e) = some .fail := by
      rcases hbb with ⟨h, _⟩ | ⟨_, h⟩
      · simp [h] at hb
      · exact h
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n =>
      ahead_false st _ _ _ _ pos.val n (hP n))⟩

end seedbed_python.parser
