import Proofs.Parser.FstringMiddleLoop
import Proofs.Parser.StringConcat
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def StepC (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) :
    Nat → Nat → Option (Spec.Res Spec.Value) :=
  fun n e => (StepN st src toks .fstring n e).bind
    (chooseNext 0 ((StepN st src toks .string n e).bind (chooseNext 1 (some .fail))))

theorem stepC_exec (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (n e : Nat) :
    StepC st src toks n e = Spec.exec (specSrc src) (specToks toks)
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) []
      (.choice [.ref .fstring, .ref .string]) e := by
  simp only [StepC, StepN, Spec.exec, Spec.execChoice, Spec.seedFor]
  rfl

theorem stepC_choice (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (n e : Nat) :
    StepC st src toks n e = Spec.execChoice (specSrc src) (specToks toks)
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) []
      [.ref .fstring, .ref .string] 0 e := by
  simp only [StepC, StepN, Spec.execChoice, Spec.exec, Spec.seedFor]
  rfl

theorem sq_plus_choice (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) (n : Nat)
    (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st (specSrc src) (specToks toks) n [.plus (.choice [.ref .fstring, .ref .string])] acc q =
      ((Spec.iterate (StepC st src toks n) (toks.val.length + 1) q []).map Spec.plusRes).bind
        (plusK acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, hl]
  rw [show (fun q => Spec.execChoice (specSrc src) (specToks toks)
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n []) []
      [Spec.Peg.ref Spec.Rule.fstring, Spec.Peg.ref Spec.Rule.string] 0 q) = StepC st src toks n from
    funext (fun e => (stepC_choice st src toks n e).symm)]
  congr 1
  funext res
  cases res <;> simp [plusK]

theorem plusC_fail (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (acc : List (Spec.PTree Spec.Value)) (q e : Nat)
    (h : IterAns (StepC st src toks) toks.val.length [] q (.ok (.list []) e)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n [.plus (.choice [.ref .fstring, .ref .string])] acc q)
      .fail := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_choice, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusK]

theorem plusC_ok (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (acc : List (Spec.PTree Spec.Value)) (q e : Nat)
    (a : Spec.PTree Spec.Value) (rest : List (Spec.PTree Spec.Value))
    (h : IterAns (StepC st src toks) toks.val.length [] q (.ok (.list (a :: rest)) e)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n [.plus (.choice [.ref .fstring, .ref .string])] acc q)
      (.ok (.seq (acc ++ [.list (a :: rest)])) e) := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_choice, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusK]

theorem plusC_error (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (acc : List (Spec.PTree Spec.Value)) (q : Nat)
    (h : IterAns (StepC st src toks) toks.val.length [] q .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n [.plus (.choice [.ref .fstring, .ref .string])] acc q)
      .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_choice, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusK]

theorem plusC_none (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (acc : List (Spec.PTree Spec.Value)) (q f : Nat)
    (h : IterNone (StepC st src toks) f [] q) :
    SQ st (specSrc src) (specToks toks) f [.plus (.choice [.ref .fstring, .ref .string])] acc q = none := by
  rw [sq_plus_choice, h (toks.val.length + 1)]
  rfl

theorem string_part_eq : string.string_part = orElse string.parse_fstring string.parse_string := by
  funext src s pos x
  unfold string.string_part orElse
  rfl

theorem bare_ref_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (N : Spec.Rule) (fN : RuleFn) (pos y : Usize) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (hQ : ∀ nodes v hit, Means nodes hit.value v → Q nodes (.val (.node v)) hit)
    (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hf : f ≤ y.val / 2) (hT : RuleSpec st toks src N fN y) :
    AltSpec st toks src seeds pos fN y
      (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val N) f Q := by
  intro s hg hml hm hms
  refine WP.spec_mono (hT seeds s pos he hfit hg hp hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨c1, c2, c3, c4, c5, c6, c7⟩
  exact ⟨c1, c2, c3, c4, IfOk.and c5 c7, agree_of_agrees (agrees_fuel_le st _ _ N _ _ hf _ c6)
    (Q := Q (viewOf s1)) (fun v _ h => hQ _ v _ h)⟩

def Qpart (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId) : Prop :=
  ∃ i v, t = .alt i (.val (.node v)) ∧ Means nodes hit.value v

theorem string_part_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (hfitF : SeedsFit .fstring seeds pos.val) (hfitS : SeedsFit .string seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hf : f ≤ y.val / 2)
    (hF : RuleSpec st toks src .fstring string.parse_fstring y)
    (hS : RuleSpec st toks src .string string.parse_string y) :
    AltSpec st toks src seeds pos string.string_part y (fun n => StepC st src toks n pos.val) f Qpart := by
  rw [string_part_eq]
  exact orElse_spec st toks src seeds pos y string.parse_fstring string.parse_string _ _ f 0 Qpart
    (mono_run st (specSrc src) (specToks toks) pos.val .fstring)
    (bare_ref_alt st toks src seeds .fstring _ pos y f _ (fun nodes v hit h => ⟨0, v, rfl, h⟩) hfitF he hp hf hF)
    (last_spec st toks src seeds pos y _ _ f 1 Qpart
      (bare_ref_alt st toks src seeds .string _ pos y f _ (fun nodes v hit h => ⟨1, v, rfl, h⟩) hfitS he hp hf hS))

end seedbed_python.parser
