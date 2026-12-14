import Proofs.Parser.CmpPairs
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev PairFnT (T : Type) := Slice U8 → Parser → Usize → Usize →
  Result (core.result.Result (Option (Hit T)) error.ParseError × Parser)

class Hitty (T : Type) where
  bound : T → Nat → Nat → Nat → Prop
  shift : ∀ {t n p p' e}, bound t n p e → p' ≤ p → bound t n p' e
  mean : T → Spec.Value → View → Prop
  grow : ∀ {t v l l'}, mean t v l → View.Sub l l' → mean t v l'

section
variable {T : Type}

def HitOkG [Hitty T] (toks : alloc.vec.Vec token.Token) (pos : Usize) (s : Parser) :
    core.result.Result (Option (Hit T)) error.ParseError → Prop
  | .Ok (some hit) => pos.val ≤ hit.«end».val ∧ hit.«end».val ≤ toks.val.length ∧
    Hitty.bound hit.value s.arena.nodes.val.length pos.val hit.«end».val
  | .Ok none => True
  | .Err _ => True

def SolidG (toks : alloc.vec.Vec token.Token) :
    core.result.Result (Option (Hit T)) error.ParseError → Prop
  | .Ok (some hit) => 0 < hit.«end».val ∧ ∃ h : hit.«end».val - 1 < toks.val.length,
    Spec.isLayoutKind (toks.val[hit.«end».val - 1]).kind = false
  | .Ok none => True
  | .Err _ => True

def AgreesG [Hitty T] (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (rule : Spec.Rule) (p fuel : Nat) (nodes : View) :
    core.result.Result (Option (Hit T)) error.ParseError → Prop
  | .Ok none => SpecAns st src toks rule p .noMatch
  | .Ok (some hit) => ∃ v, SpecAns st src toks rule p (.matched v hit.«end».val) ∧
    Hitty.mean hit.value v nodes
  | .Err (.InvalidSyntax _) => SpecAns st src toks rule p .error
  | .Err (.TooDeep _) => Spec.parseRule (Spec.grammar st) src toks fuel rule p = none
  | .Err .TooLarge => nodes.Big

def PostG [Hitty T] (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (rule : Spec.Rule) (pos : Usize) (fuel : Nat) (s : Parser)
    (r : core.result.Result (Option (Hit T)) error.ParseError)
    (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOkG toks pos s' r ∧ SolidG toks r ∧
    IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val) ∧
    AgreesG st (specSrc src) (specToks toks) rule pos.val fuel (viewOf s') r ∧
    IfOk r (MemoSolid toks s'.memo.val)

def SpecG [Hitty T] (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (rule : Spec.Rule)
    (f : PairFnT T) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit rule seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    f src s pos b ⦃ r s' => PostG st toks src seeds rule pos (b.val / 2) s r s' ⦄

theorem agreesG_fuel_le [Hitty T] (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (R : Spec.Rule) (p : Nat)
    (nodes : View) {φ f : Nat} (hf : f ≤ φ)
    (r : core.result.Result (Option (Hit T)) error.ParseError)
    (h : AgreesG st src toks R p φ nodes r) : AgreesG st src toks R p f nodes r := by
  match r, h with
  | .Ok none, h => exact h
  | .Ok (some hit), h => exact h
  | .Err (.InvalidSyntax _), h => exact h
  | .Err (.TooDeep _), h => exact parseRule_none_le st src toks hf h
  | .Err .TooLarge, h => exact h

def AgreeG (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q : Spec.PTree Spec.Value → Hit T → Prop) (L : Prop) :
    core.result.Result (Option (Hit T)) error.ParseError → Prop
  | .Ok none => Eventually F .fail
  | .Ok (some hit) => ∃ t, Eventually F (.ok t hit.«end».val) ∧ Q t hit
  | .Err (.InvalidSyntax _) => Eventually F .error
  | .Err (.TooDeep _) => F f = none
  | .Err .TooLarge => L


theorem agreeG_first {Fa Fr : Nat → Option (Spec.Res Spec.Value)} {f i : Nat}
    {Q : Spec.PTree Spec.Value → Hit T → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit T)) error.ParseError}
    (h : AgreeG Fa f (fun t hit => Q (.alt i t) hit) L r) (hne : r ≠ .Ok none) :
    AgreeG (fun n => (Fa n).bind (chooseNext i (Fr n))) f Q L r := by
  match r, h with
  | .Ok none, _ => exact absurd rfl hne
  | .Ok (some hit), ⟨t, ev, hq⟩ =>
    exact ⟨.alt i t, eventually_bind ev (eventually_const (fun _ => rfl)), hq⟩
  | .Err (.InvalidSyntax _), ev => exact eventually_bind ev (eventually_const (fun _ => rfl))
  | .Err (.TooDeep _), h =>
    show (Fa f).bind (chooseNext i (Fr f)) = none
    rw [show Fa f = none from h]
    rfl
  | .Err .TooLarge, h => exact h

theorem agreeG_next {Fa Fr : Nat → Option (Spec.Res Spec.Value)} {f i : Nat}
    {Q : Spec.PTree Spec.Value → Hit T → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit T)) error.ParseError}
    (hm : Mono Fa) (h1 : Eventually Fa .fail) (h2 : AgreeG Fr f Q L r) :
    AgreeG (fun n => (Fa n).bind (chooseNext i (Fr n))) f Q L r := by
  have ev : ∀ {x}, Eventually Fr x → Eventually (fun n => (Fa n).bind (chooseNext i (Fr n))) x :=
    fun hx => eventually_bind h1 hx
  match r, h2 with
  | .Ok none, h2 => exact ev h2
  | .Ok (some hit), ⟨t, e2, hq⟩ => exact ⟨t, ev e2, hq⟩
  | .Err (.InvalidSyntax _), h2 => exact ev h2
  | .Err (.TooDeep _), h2 =>
    show (Fa f).bind (chooseNext i (Fr f)) = none
    cases ha : Fa f with
    | none => rfl
    | some a =>
      rw [eventually_unique hm h1 f ha]
      exact h2
  | .Err .TooLarge, h2 => exact h2

theorem agreeG_last {Fa : Nat → Option (Spec.Res Spec.Value)} {f i : Nat}
    {Q : Spec.PTree Spec.Value → Hit T → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit T)) error.ParseError}
    (h : AgreeG Fa f (fun t hit => Q (.alt i t) hit) L r) :
    AgreeG (fun n => (Fa n).bind (chooseNext i (some .fail))) f Q L r := by
  by_cases hr : r = .Ok none
  · subst hr
    exact eventually_bind h (eventually_const (fun _ => rfl))
  · exact agreeG_first h hr

theorem agreeG_tail {F : Nat → Option (Spec.Res Spec.Value)} {f : Nat} {k : Spec.PTree Spec.Value → Spec.PTree Spec.Value}
    {Q Q' : Spec.PTree Spec.Value → Hit T → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit T)) error.ParseError}
    (h : AgreeG F f Q L r) (hq : ∀ t hit, Q t hit → Q' (k t) hit) :
    AgreeG (fun n => (F n).bind (tailRes k)) f Q' L r := by
  match r, h with
  | .Ok none, h => exact eventually_bind h (eventually_const (fun _ => rfl))
  | .Ok (some hit), ⟨t, ev, h⟩ => exact ⟨k t, eventually_bind ev (eventually_const (fun _ => rfl)), hq t hit h⟩
  | .Err (.InvalidSyntax _), h => exact eventually_bind h (eventually_const (fun _ => rfl))
  | .Err (.TooDeep _), h =>
    show (F f).bind (tailRes k) = none
    rw [show F f = none from h]
    rfl
  | .Err .TooLarge, h => exact h


theorem agreeG_bind {Fa : Nat → Option (Spec.Res Spec.Value)}
    {K : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)} {a : Spec.Res Spec.Value} {f : Nat}
    {Q : Spec.PTree Spec.Value → Hit T → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit T)) error.ParseError}
    (hm : Mono Fa) (h1 : Eventually Fa a) (h2 : AgreeG (fun n => K n a) f Q L r) :
    AgreeG (fun n => (Fa n).bind (K n)) f Q L r := by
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


def AltPostG [Hitty T] (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit T → Prop) (s : Parser)
    (r : core.result.Result (Option (Hit T)) error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOkG toks pos s' r ∧ SolidG toks r ∧
    IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val) ∧
    AgreeG F f (Q (viewOf s')) (viewOf s').Big r

def AltSpecG [Hitty T] (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (g : PairFnT T) (x : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit T → Prop) : Prop :=
  ∀ s, Good toks s → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    g src s pos x ⦃ r s' => AltPostG st toks src seeds pos F f Q s r s' ⦄

def orElseG (f0 fr : PairFnT T) : PairFnT T := fun src s pos x => do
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
        (Option (Hit T)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem orElseG_spec [Hitty T] (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f0 fr : PairFnT T) (F0 Fr : Nat → Option (Spec.Res Spec.Value)) (f i : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit T → Prop) (hm : Mono F0)
    (h0 : AltSpecG st toks src seeds pos f0 x F0 f (fun nodes t hit => Q nodes (.alt i t) hit))
    (hr : AltSpecG st toks src seeds pos fr x Fr f Q) :
    AltSpecG st toks src seeds pos (orElseG f0 fr) x (fun n => (F0 n).bind (chooseNext i (Fr n))) f Q := by
  intro s hg hml hm' hms
  unfold orElseG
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
      exact ⟨a1, a2, trivial, trivial, trivial, agreeG_first a6 (by simp [resErr])⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | some hit =>
      simp only [WP.spec_ok]
      exact ⟨a1, a2, a3, a4, a5, agreeG_first a6 (by simp)⟩
    | none =>
      simp only []
      step with hr s1 a1 (by rw [a2.1]; exact hml) a5.1 a5.2 as ⟨r2, s2, h2⟩
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
      exact ⟨b1, a2.trans b2, b3, b4, b5, agreeG_next hm a6 b6⟩

theorem last_specG [Hitty T] (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (g : PairFnT T) (F : Nat → Option (Spec.Res Spec.Value)) (f i : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit T → Prop)
    (h : AltSpecG st toks src seeds pos g x F f (fun nodes t hit => Q nodes (.alt i t) hit)) :
    AltSpecG st toks src seeds pos g x (fun n => (F n).bind (chooseNext i (some .fail))) f Q := by
  intro s hg hml hm hms
  refine WP.spec_mono (h s hg hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  exact ⟨a1, a2, a3, a4, a5, agreeG_last a6⟩


theorem orElseG_zero (f0 fr : PairFnT T) (src : Slice U8) (s : Parser) (pos x : Usize)
    (hz : f0 src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄) :
    orElseG f0 fr src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄ := by
  unfold orElseG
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



def ActQG [Hitty T] (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (R : Spec.Rule) (p : Nat) (nodes : View)
    (t : Spec.PTree Spec.Value) (hit : Hit T) : Prop :=
  ∃ v, (Spec.grammar st).action src toks R p hit.«end».val t = v ∧ Hitty.mean hit.value v nodes

theorem agreesG_of_chain [Hitty T] (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (R : Spec.Rule) (p : Nat)
    (C : Nat → Option (Spec.Res Spec.Value))
    (hC : ∀ n, Spec.run (Spec.grammar st) src toks (n + 1) [] p R =
      (C n).map (Spec.ruleRes (Spec.grammar st) src toks R p))
    (nodes : View) (f φ : Nat) (hφ : φ ≤ f + 1)
    (r : core.result.Result (Option (Hit T)) error.ParseError)
    (h : AgreeG C f (ActQG st src toks R p nodes) nodes.Big r) : AgreesG st src toks R p φ nodes r := by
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

def RawSpecG [Hitty T] (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (R : Spec.Rule)
    (g : PairFnT T) (x : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit R seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    g src s pos x ⦃ r s' => PostG st toks src seeds R pos ((x.val + 1) / 2) s r s' ⦄

theorem raw_of_altG [Hitty T] (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R : Spec.Rule) (g : PairFnT T) (x pos : Usize) (s : Parser) (C : Nat → Option (Spec.Res Spec.Value))
    (hC : ∀ n, Spec.run (Spec.grammar st) (specSrc src) (specToks toks) (n + 1) [] pos.val R =
      (C n).map (Spec.ruleRes (Spec.grammar st) (specSrc src) (specToks toks) R pos.val))
    (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val)
    (h : AltSpecG st toks src seeds pos g x C ((x.val + 1) / 2 - 1)
      (ActQG st (specSrc src) (specToks toks) R pos.val)) :
    g src s pos x ⦃ r s' => PostG st toks src seeds R pos ((x.val + 1) / 2) s r s' ⦄ := by
  refine WP.spec_mono (h s hg hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  exact ⟨a1, a2, a3, a4, ifOk_fst a5, agreesG_of_chain st _ _ R _ C hC _ _ _ (by scalar_tac) r a6, ifOk_snd a5⟩

theorem raw_zeroG [Hitty T] (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (R : Spec.Rule) (g : PairFnT T) (x pos : Usize) (s : Parser) (hx : x.val = 0) (hg : Good toks s)
    (h : g src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄) :
    g src s pos x ⦃ r s' => PostG st toks src seeds R pos ((x.val + 1) / 2) s r s' ⦄ := by
  refine WP.spec_mono h ?_
  rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩
  refine ⟨hg, Grow.refl _, trivial, trivial, trivial, ?_, trivial⟩
  simp only [AgreesG, hx]
  exact parseRule_zero st _ _ _ _

def viaDescendG (g : PairFnT T) : PairFnT T := fun src s pos b => do
  let r ← descend s pos b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => g src s pos val
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit T)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s)

theorem viaDescendG_zero (g : PairFnT T) (src : Slice U8) (s : Parser) (pos x : Usize) (hx : x.val = 0) :
    viaDescendG g src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄ := by
  unfold viaDescendG
  step with descend_full as ⟨r0, hr0⟩
  step as ⟨cf, hcf⟩
  rcases hr0 with ⟨y, rfl, hy⟩ | ⟨hb0, o, rfl⟩
  · scalar_tac
  · cases cf with
    | Continue y => simp [unbranch] at hcf
    | Break e =>
      cases e with
      | Ok y => exact nomatch y
      | Err e =>
        simp [unbranch] at hcf
        subst hcf
        step*
        simp_all [resErr]

theorem viaDescendG_pos {P : core.result.Result (Option (Hit T)) error.ParseError → Parser → Prop}
    (g : PairFnT T) (src : Slice U8) (s : Parser) (pos x : Usize) (hx : 0 < x.val)
    (hg : ∀ y, y.val + 1 = x.val → g src s pos y ⦃ r s' => P r s' ⦄) :
    viaDescendG g src s pos x ⦃ r s' => P r s' ⦄ := by
  unfold viaDescendG
  step with descend_full as ⟨r0, hr0⟩
  step as ⟨cf, hcf⟩
  rcases hr0 with ⟨y, rfl, hy⟩ | ⟨hb0, o, rfl⟩
  · cases cf with
    | Break e => cases e with
      | Ok y => exact nomatch y
      | Err e => simp [unbranch] at hcf
    | Continue y =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      exact hg _ hy
  · scalar_tac

theorem desc_g_step [Hitty T] (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (R : Spec.Rule)
    (g : PairFnT T) (b : Usize) (hg : ∀ c, c.val + 1 = b.val → RawSpecG st toks src R g c) :
    SpecG st toks src R (viaDescendG g) b := by
  intro seeds s pos he hfit hgd hp hml hm hms
  by_cases hb : b.val = 0
  · refine WP.spec_mono (viaDescendG_zero g src s pos b hb) ?_
    rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩
    refine ⟨hgd, Grow.refl _, trivial, trivial, trivial, ?_, trivial⟩
    simp only [AgreesG, hb, Nat.zero_div]
    exact parseRule_zero st _ _ _ _
  · refine viaDescendG_pos g src s pos b (by scalar_tac) (fun y hy => ?_)
    have hf : (y.val + 1) / 2 = b.val / 2 := by rw [hy]
    have h := hg y hy seeds s pos he hfit hgd hp hml hm hms
    rw [hf] at h
    exact h

end

end seedbed_python.parser
