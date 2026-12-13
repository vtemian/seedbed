import Proofs.Parser.ListSpec
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def AgreeV (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q : Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop) (L : Prop) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError → Prop
  | .Ok none => Eventually F .fail
  | .Ok (some hit) => ∃ t, Eventually F (.ok t hit.«end».val) ∧ Q t hit
  | .Err (.InvalidSyntax _) => Eventually F .error
  | .Err (.TooDeep _) => F f = none
  | .Err .TooLarge => L


theorem agreeV_first {Fa Fr : Nat → Option (Spec.Res Spec.Value)} {f i : Nat}
    {Q : Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError}
    (h : AgreeV Fa f (fun t hit => Q (.alt i t) hit) L r) (hne : r ≠ .Ok none) :
    AgreeV (fun n => (Fa n).bind (chooseNext i (Fr n))) f Q L r := by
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

theorem agreeV_next {Fa Fr : Nat → Option (Spec.Res Spec.Value)} {f i : Nat}
    {Q : Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError}
    (hm : Mono Fa) (h1 : Eventually Fa .fail) (h2 : AgreeV Fr f Q L r) :
    AgreeV (fun n => (Fa n).bind (chooseNext i (Fr n))) f Q L r := by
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

theorem agreeV_last {Fa : Nat → Option (Spec.Res Spec.Value)} {f i : Nat}
    {Q : Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError}
    (h : AgreeV Fa f (fun t hit => Q (.alt i t) hit) L r) :
    AgreeV (fun n => (Fa n).bind (chooseNext i (some .fail))) f Q L r := by
  by_cases hr : r = .Ok none
  · subst hr
    exact eventually_bind h (eventually_const (fun _ => rfl))
  · exact agreeV_first h hr

theorem agreeV_tail {F : Nat → Option (Spec.Res Spec.Value)} {f : Nat} {k : Spec.PTree Spec.Value → Spec.PTree Spec.Value}
    {Q Q' : Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError}
    (h : AgreeV F f Q L r) (hq : ∀ t hit, Q t hit → Q' (k t) hit) :
    AgreeV (fun n => (F n).bind (tailRes k)) f Q' L r := by
  match r, h with
  | .Ok none, h => exact eventually_bind h (eventually_const (fun _ => rfl))
  | .Ok (some hit), ⟨t, ev, h⟩ => exact ⟨k t, eventually_bind ev (eventually_const (fun _ => rfl)), hq t hit h⟩
  | .Err (.InvalidSyntax _), h => exact eventually_bind h (eventually_const (fun _ => rfl))
  | .Err (.TooDeep _), h =>
    show (F f).bind (tailRes k) = none
    rw [show F f = none from h]
    rfl
  | .Err .TooLarge, h => exact h


theorem agreeV_bind {Fa : Nat → Option (Spec.Res Spec.Value)}
    {K : Nat → Spec.Res Spec.Value → Option (Spec.Res Spec.Value)} {a : Spec.Res Spec.Value} {f : Nat}
    {Q : Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError}
    (hm : Mono Fa) (h1 : Eventually Fa a) (h2 : AgreeV (fun n => K n a) f Q L r) :
    AgreeV (fun n => (Fa n).bind (K n)) f Q L r := by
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


def AltPostVW (k : Nat) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop) (s : Parser)
    (r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOkLW k toks pos s' r ∧ SolidL toks r ∧
    IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
      MemoSolid toks s'.memo.val) ∧
    AgreeV F f (Q (viewOf s')) (viewOf s').Big r

abbrev AltPostV := @AltPostVW 0

def AltSpecVW (k : Nat) (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (g : ListFn) (x : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop) : Prop :=
  ∀ s, Good toks s → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    g src s pos x ⦃ r s' => AltPostVW k st toks src seeds pos F f Q s r s' ⦄

abbrev AltSpecV := @AltSpecVW 0

def orElseV (f0 fr : ListFn) : ListFn := fun src s pos x => do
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
        (Option (Hit (alloc.vec.Vec tree.NodeId))) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem orElseV_spec {k : Nat} (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f0 fr : ListFn) (F0 Fr : Nat → Option (Spec.Res Spec.Value)) (f i : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop) (hm : Mono F0)
    (h0 : AltSpecVW k st toks src seeds pos f0 x F0 f (fun nodes t hit => Q nodes (.alt i t) hit))
    (hr : AltSpecVW k st toks src seeds pos fr x Fr f Q) :
    AltSpecVW k st toks src seeds pos (orElseV f0 fr) x (fun n => (F0 n).bind (chooseNext i (Fr n))) f Q := by
  intro s hg hml hm' hms
  unfold orElseV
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
      exact ⟨a1, a2, trivial, trivial, trivial, agreeV_first a6 (by simp [resErr])⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | some hit =>
      simp only [WP.spec_ok]
      exact ⟨a1, a2, a3, a4, a5, agreeV_first a6 (by simp)⟩
    | none =>
      simp only []
      step with hr s1 a1 (by rw [a2.1]; exact hml) a5.1 a5.2 as ⟨r2, s2, h2⟩
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
      exact ⟨b1, a2.trans b2, b3, b4, b5, agreeV_next hm a6 b6⟩

theorem last_specV {k : Nat} (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (g : ListFn) (F : Nat → Option (Spec.Res Spec.Value)) (f i : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit (alloc.vec.Vec tree.NodeId) → Prop)
    (h : AltSpecVW k st toks src seeds pos g x F f (fun nodes t hit => Q nodes (.alt i t) hit)) :
    AltSpecVW k st toks src seeds pos g x (fun n => (F n).bind (chooseNext i (some .fail))) f Q := by
  intro s hg hml hm hms
  refine WP.spec_mono (h s hg hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  exact ⟨a1, a2, a3, a4, a5, agreeV_last a6⟩


theorem orElseV_zero (f0 fr : ListFn) (src : Slice U8) (s : Parser) (pos x : Usize)
    (hz : f0 src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄) :
    orElseV f0 fr src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄ := by
  unfold orElseV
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


end seedbed_python.parser
