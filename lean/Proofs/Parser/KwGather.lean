import Proofs.Parser.KwLoop2
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (k : token.TokenKind)
  (N : Spec.Rule)

theorem gstep_mono (e : Nat) : Mono (fun n => GStep st src toks k N n e) := by
  intro n m h
  unfold GStep
  apply Spec.afterSep_le
  · exact Spec.exec_le _ _ (fun q r' => Spec.run_le _ _ (Spec.grammar st) n m h _ q r') _ _ e
  · intro q
    exact Spec.exec_le _ _ (fun q r' => Spec.run_le _ _ (Spec.grammar st) n m h _ q r') _ _ q

theorem iter_mono (K q : Nat) (acc : List (Spec.PTree Spec.Value)) :
    Mono (fun n => Spec.iterate (GStep st src toks k N n) K q acc) :=
  fun n m h => Spec.iterate_le (fun e => gstep_mono st src toks k N e n m h) K K (Nat.le_refl _) q acc

theorem gather_then_none (p q f : Nat) (t : Spec.PTree Spec.Value) (L : List (Spec.PTree Spec.Value))
    (e' : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N) (.ok t q))
    (h : IterAns (GStep st src toks k N) toks.val.length [t] q (.ok (.list L) e'))
    (hn : SQ st (specSrc src) (specToks toks) f rest (acc ++ [.list L]) e' = none) :
    SQ st (specSrc src) (specToks toks) f (.gather (.tok k) (.ref N) :: rest) acc p = none := by
  rw [sq_gather]
  cases hr : Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] p N with
  | none => rfl
  | some a =>
    have hu := eventually_unique (mono_run st (specSrc src) (specToks toks) p N) hev f hr
    subst hu
    simp only [Option.bind_some, gatherK]
    cases hi : Spec.iterate (GStep st src toks k N f) (toks.val.length + 1) q [t] with
    | none => rfl
    | some a' =>
      obtain ⟨n₀, hn0⟩ := h
      have hfin : Eventually (fun n => Spec.iterate (GStep st src toks k N n) (toks.val.length + 1) q [t])
          (.ok (.list L) e') :=
        ⟨n₀, fun n hn' => hn0 n (toks.val.length + 1) hn' (Nat.lt_succ_of_le (Nat.sub_le _ _))⟩
      have hu2 := eventually_unique (iter_mono st src toks k N _ q [t]) hfin f hi
      subst hu2
      simpa only [Option.bind_some, kont] using hn

theorem gather_first_ev (p : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (a : Spec.Res Spec.Value) (x : Spec.Res Spec.Value)
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N) a)
    (h : ∀ n, gatherK st src toks k N n rest acc a = some x) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok k) (.ref N) :: rest) acc p) x := by
  have e : (fun n => SQ st (specSrc src) (specToks toks) n (.gather (.tok k) (.ref N) :: rest) acc p) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] p N).bind
        (gatherK st src toks k N n rest acc) := funext (fun n => sq_gather st src toks k N n rest acc p)
  rw [e]
  exact eventually_bind hev (eventually_const (fun n => h n))

theorem gather_first_none (p f : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (h : Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] p N = none) :
    SQ st (specSrc src) (specToks toks) f (.gather (.tok k) (.ref N) :: rest) acc p = none := by
  rw [sq_gather, h]
  rfl

end

end seedbed_python.parser
