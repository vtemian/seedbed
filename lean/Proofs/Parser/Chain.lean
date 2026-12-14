import Proofs.Parser.Binary
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

def cx (p n : Nat) (e : Spec.Peg Spec.Rule) : Option (Spec.Res Spec.Value) :=
  Spec.exec src toks (Spec.run (Spec.grammar st) src toks n []) [] e p

theorem cx_mono (p : Nat) (e : Spec.Peg Spec.Rule) : Mono (fun n => cx st src toks p n e) :=
  fun n m h => Spec.exec_le src toks (fun q r' => Spec.run_le src toks (Spec.grammar st) n m h _ q r') _ e p

def preAlt (k : token.TokenKind) (N : Spec.Rule) : Spec.Peg Spec.Rule := .seq [.tok k, .ref N]

theorem preAlt_yes (p n : Nat) (k : token.TokenKind) (N : Spec.Rule) (hk : Spec.kindAt toks p = some k) :
    cx st src toks p n (preAlt k N) =
      (Spec.run (Spec.grammar st) src toks n [] (p + 1) N).bind (tailRes (fun tr => .seq [.tok p, tr])) := by
  simp [cx, preAlt, Spec.exec, Spec.execSeq, Spec.seedFor, hk, Spec.Peg.isCut]
  congr 1

theorem preAlt_no (p n : Nat) (k : token.TokenKind) (N : Spec.Rule) (hk : Spec.kindAt toks p ≠ some k) :
    cx st src toks p n (preAlt k N) = some .fail := by
  simp [cx, preAlt, Spec.exec, Spec.execSeq, Spec.seedFor, hk, Spec.Peg.isCut]

theorem passX (p n : Nat) (N : Spec.Rule) :
    cx st src toks p n (passAlt N) =
      (Spec.run (Spec.grammar st) src toks n [] p N).bind (tailRes (fun tr => .seq [tr])) := by
  simp [cx, passAlt, Spec.exec, Spec.execSeq, Spec.seedFor]
  congr 1

end

theorem agree_bind {Fa : Nat → Option (Spec.Res Spec.Value)}
    {K : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)} {a : Spec.Res Spec.Value} {f : Nat}
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hm : Mono Fa) (h1 : Eventually Fa a) (h2 : Agree (fun n => K n a) f Q L r) :
    Agree (fun n => (Fa n).bind (K n)) f Q L r := by
  have ev : ∀ {x}, Eventually (fun n => K n a) x → Eventually (fun n => (Fa n).bind (K n)) x :=
    fun hx => eventually_bind h1 hx
  match r, h2 with
  | .Ok none, h2 => exact ev h2
  | .Ok (some hit), ⟨t, e2, hq⟩ => exact ⟨t, ev e2, hq⟩
  | .Err (.InvalidSyntax _), h2 => exact ev h2
  | .Err (.TooDeep _), h2 =>
    show (Fa f).bind (K f) = none
    cases ha : Fa f with
    | none => rfl
    | some a' =>
      rw [eventually_unique hm h1 f ha]
      exact h2
  | .Err .TooLarge, h2 => exact h2

theorem mono_run (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (q : Nat) (r : Spec.Rule) :
    Mono (fun n => Spec.run (Spec.grammar st) src toks n [] q r) :=
  fun n m h => Spec.run_le src toks (Spec.grammar st) n m h [] q r

theorem ifOk_fst {T E : Type} {r : core.result.Result T E} {A B : Prop} (h : IfOk r (A ∧ B)) : IfOk r A := by
  cases r with
  | Ok _ => exact h.1
  | Err _ => trivial

theorem ifOk_snd {T E : Type} {r : core.result.Result T E} {A B : Prop} (h : IfOk r (A ∧ B)) : IfOk r B := by
  cases r with
  | Ok _ => exact h.2
  | Err _ => trivial

def AltPost (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) (s : Parser)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧ Solid toks r ∧
    IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val) ∧
    Agree F f (Q (viewOf s')) (viewOf s').Big r

def AltSpec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (g : RuleFn) (x : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) : Prop :=
  ∀ s, Good toks s → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    g src s pos x ⦃ r s' => AltPost st toks src seeds pos F f Q s r s' ⦄

def orElse (f0 fr : RuleFn) : RuleFn := fun src s pos x => do
  let (r, s1) ← f0 src s pos x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => fr src s1 pos x
    | some _ => ok (core.result.Result.Ok val, s1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem orElse_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f0 fr : RuleFn) (F0 Fr : Nat → Option (Spec.Res Spec.Value)) (f i : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) (hm : Mono F0)
    (h0 : AltSpec st toks src seeds pos f0 x F0 f (fun nodes t hit => Q nodes (.alt i t) hit))
    (hr : AltSpec st toks src seeds pos fr x Fr f Q) :
    AltSpec st toks src seeds pos (orElse f0 fr) x (fun n => (F0 n).bind (chooseNext i (Fr n))) f Q := by
  intro s hg hml hm' hms
  unfold orElse
  step with h0 s hg hml hm' hms as ⟨r1, s1, h1⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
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
      exact ⟨a1, a2, trivial, trivial, trivial, agree_first a6 (by simp [resErr])⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | some hit =>
      simp only [WP.spec_ok]
      exact ⟨a1, a2, a3, a4, a5, agree_first a6 (by simp)⟩
    | none =>
      simp only []
      step with hr s1 a1 (by rw [a2.1]; exact hml) a5.1 a5.2 as ⟨r2, s2, h2⟩
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
      exact ⟨b1, a2.trans b2, b3, b4, b5, agree_next hm a6 b6⟩

theorem last_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (g : RuleFn) (F : Nat → Option (Spec.Res Spec.Value)) (f i : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (h : AltSpec st toks src seeds pos g x F f (fun nodes t hit => Q nodes (.alt i t) hit)) :
    AltSpec st toks src seeds pos g x (fun n => (F n).bind (chooseNext i (some .fail))) f Q := by
  intro s hg hml hm hms
  refine WP.spec_mono (h s hg hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  exact ⟨a1, a2, a3, a4, a5, agree_last a6⟩

def ActQ (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (R : Spec.Rule) (p : Nat) (nodes : View)
    (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId) : Prop :=
  ∃ v, (Spec.grammar st).action src toks R p hit.«end».val t = .node v ∧ Means nodes hit.value v

theorem agrees_of_chain (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (R : Spec.Rule) (p : Nat)
    (C : Nat → Option (Spec.Res Spec.Value))
    (hC : ∀ n, Spec.run (Spec.grammar st) src toks (n + 1) [] p R =
      (C n).map (Spec.ruleRes (Spec.grammar st) src toks R p))
    (nodes : View) (f φ : Nat) (hφ : φ ≤ f + 1)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError)
    (h : Agree C f (ActQ st src toks R p nodes) nodes.Big r) : Agrees st src toks R p φ nodes r := by
  have ev : ∀ {x}, Eventually C x →
      SpecAns st src toks R p (Spec.Res.outcome (Spec.ruleRes (Spec.grammar st) src toks R p x)) := by
    intro x hx
    obtain ⟨n₀, hn⟩ := hx
    refine ⟨n₀ + 1, fun n hn' => ?_⟩
    obtain ⟨m, rfl, hm⟩ := succ_of_le hn'
    unfold Spec.parseRule
    rw [hC m, hn m hm]
    rfl
  match r, h with
  | .Ok none, h => exact ev h
  | .Ok (some hit), ⟨t, h1, v, h2, h3⟩ =>
    refine ⟨v, ?_, h3⟩
    have := ev h1
    simp only [Spec.ruleRes, h2] at this
    exact this
  | .Err (.InvalidSyntax _), h => exact ev h
  | .Err (.TooDeep _), h =>
    have h0 : Spec.parseRule (Spec.grammar st) src toks (f + 1) R p = none := by
      unfold Spec.parseRule
      rw [hC f, show C f = none from h]
      rfl
    exact parseRule_none_le st src toks hφ h0
  | .Err .TooLarge, h => exact h

theorem agrees_fuel_le (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (R : Spec.Rule) (p : Nat)
    (nodes : View) {φ f : Nat} (hf : f ≤ φ)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError)
    (h : Agrees st src toks R p φ nodes r) : Agrees st src toks R p f nodes r := by
  match r, h with
  | .Ok none, h => exact h
  | .Ok (some hit), h => exact h
  | .Err (.InvalidSyntax _), h => exact h
  | .Err (.TooDeep _), h => exact parseRule_none_le st src toks hf h
  | .Err .TooLarge, h => exact h

def RawSpec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (R : Spec.Rule)
    (g : RuleFn) (x : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit R seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    g src s pos x ⦃ r s' => RulePost st toks src seeds R pos ((x.val + 1) / 2) s r s' ⦄

theorem raw_of_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R : Spec.Rule) (g : RuleFn) (x pos : Usize) (s : Parser) (C : Nat → Option (Spec.Res Spec.Value))
    (hC : ∀ n, Spec.run (Spec.grammar st) (specSrc src) (specToks toks) (n + 1) [] pos.val R =
      (C n).map (Spec.ruleRes (Spec.grammar st) (specSrc src) (specToks toks) R pos.val))
    (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val)
    (h : AltSpec st toks src seeds pos g x C ((x.val + 1) / 2 - 1)
      (ActQ st (specSrc src) (specToks toks) R pos.val)) :
    g src s pos x ⦃ r s' => RulePost st toks src seeds R pos ((x.val + 1) / 2) s r s' ⦄ := by
  refine WP.spec_mono (h s hg hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  exact ⟨a1, a2, a3, a4, ifOk_fst a5, agrees_of_chain st _ _ R _ C hC _ _ _ (by scalar_tac) r a6, ifOk_snd a5⟩

theorem raw_zero (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R : Spec.Rule) (g : RuleFn) (x pos : Usize) (s : Parser) (hx : x.val = 0) (hg : Good toks s)
    (h : g src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄) :
    g src s pos x ⦃ r s' => RulePost st toks src seeds R pos ((x.val + 1) / 2) s r s' ⦄ := by
  refine WP.spec_mono h ?_
  rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩
  refine ⟨hg, Grow.refl _, trivial, trivial, trivial, ?_, trivial⟩
  simp only [Agrees, hx]
  exact parseRule_zero st _ _ _ _

theorem orElse_zero (f0 fr : RuleFn) (src : Slice U8) (s : Parser) (pos x : Usize)
    (hz : f0 src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄) :
    orElse f0 fr src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄ := by
  unfold orElse
  step with hz as ⟨r1, s1, h1, o, h2⟩
  subst h1 h2
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue y => simp [unbranch] at hcf
  | Break e =>
    cases e with
    | Ok y => exact nomatch y
    | Err e =>
      simp [unbranch] at hcf
      subst hcf
      step*
      simp_all [resErr]

theorem chain_run (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (R : Spec.Rule) (p : Nat)
    (alts : List (Spec.Peg Spec.Rule)) (last : Spec.Peg Spec.Rule)
    (hl : (Spec.grammar st).leftRec R = false)
    (hbody : (Spec.grammar st).body R = .choice (alts ++ [last])) (n : Nat) :
    Spec.run (Spec.grammar st) src toks (n + 1) [] p R =
      (chainTo (alts.map (cx st src toks p n)) 0 (cx st src toks p n last)).map
        (Spec.ruleRes (Spec.grammar st) src toks R p) := by
  rw [Spec.run_succ]
  simp only [hl, Bool.false_eq_true, ↓reduceIte, Spec.keep_nil, hbody, Spec.exec, execChoice_chain]
  rfl

theorem pass_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R N : Spec.Rule) (i : Nat) (fN : RuleFn) (pos y : Usize) (f : Nat)
    (hact : ∀ q v, (Spec.grammar st).action (specSrc src) (specToks toks) R pos.val q (.alt i (.seq [.val (.node v)])) = .node v)
    (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hf : f ≤ y.val / 2) (hT : RuleSpec st toks src N fN y) :
    AltSpec st toks src seeds pos fN y (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt N)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt i t) hit) := by
  intro s hg hml hm hms
  refine WP.spec_mono (hT seeds s pos he hfit hg hp hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨c1, c2, c3, c4, c5, c6, c7⟩
  have hA := agree_tail (k := fun tr => .seq [tr])
    (Q' := fun t hit => ActQ st (specSrc src) (specToks toks) R pos.val (viewOf s1) (.alt i t) hit)
    (agree_of_agrees (agrees_fuel_le st _ _ N _ _ hf _ c6)
      (Q := fun t hit => ∃ v, t = .val (.node v) ∧ Means (viewOf s1) hit.value v) (fun v _ h => ⟨v, rfl, h⟩))
    (fun t hit ⟨v, htv, hmv⟩ => ⟨v, by rw [htv]; exact hact _ v, hmv⟩)
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt N)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val N).bind
        (tailRes (fun tr => .seq [tr])) := funext (fun n => passX st _ _ pos.val n N)
  rw [← hF] at hA
  exact ⟨c1, c2, c3, c4, IfOk.and c5 c7, hA⟩

end seedbed_python.parser
