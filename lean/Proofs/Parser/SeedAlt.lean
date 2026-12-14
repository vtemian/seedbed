import Proofs.Parser.GrowG
import Proofs.Parser.Chain
import Proofs.Parser.SeedPos
import Proofs.Parser.Cond
import Proofs.Parser.CmpPairs
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def seedThen (M : Memoized) (tail : Hit tree.NodeId → RuleFn) : RuleFn := fun src s pos x => do
  let (r, s1) ← parseLR M src s pos x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none =>
      let r1 ← no_match tree.NodeId
      ok (r1, s1)
    | some left => tail left src s1 pos x
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem seedThen_zero (M : Memoized) (tail : Hit tree.NodeId → RuleFn) (src : Slice U8) (s : Parser)
    (pos x : Usize) (hx : x.val = 0) :
    seedThen M tail src s pos x ⦃ r s' => s' = s ∧ ∃ o, r = .Err (.TooDeep o) ⦄ := by
  unfold seedThen
  step with parseLR_zero M src s pos x hx as ⟨r, s1, h1, o, h2⟩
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

theorem SeedsFit.add_later {rule : Spec.Rule} {rule' : Spec.Rule} {seeds : Seeds} {pos q : Nat}
    {m : Memoized} (best : Spec.Res Spec.Value) (h : SeedsFit rule seeds pos) (hq : pos < q) :
    SeedsFit rule' (addSeed seeds m pos best) q := by
  intro m' i b' hs
  simp only [addSeed] at hs
  split at hs
  · rename_i hc
    obtain ⟨-, rfl⟩ := hc
    exact Or.inl hq
  · rcases h m' i b' hs with hi | ⟨hi, -⟩
    · exact Or.inl (Nat.lt_trans hi hq)
    · exact Or.inl (hi ▸ hq)

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
  (R : Spec.Rule) (p : Nat) (rest : List (Spec.Peg Spec.Rule))

theorem bx_seq_fail (n : Nat) :
    bx st src toks R p .fail n (.seq (.ref R :: rest)) = some .fail := by
  simp [bx, Spec.exec, Spec.execSeq, Spec.seedFor]

theorem bx_seq_ok (n : Nat) (t : Spec.PTree Spec.Value) (q : Nat)
    (hb : Spec.ResFits toks.length p (.ok t q)) (hpq : p < q) (hq : q ≤ toks.length) :
    bx st src toks R p (.ok t q) n (.seq (.ref R :: rest)) = SQ st src toks n rest [t] q := by
  simp only [bx, Spec.exec, Spec.execSeq, Spec.seedFor, and_self, ↓reduceIte, Option.bind_some,
    Spec.Peg.isCut, Bool.or_false, List.nil_append]
  exact Spec.execSeq_far src toks (Spec.grammar st) n R p q _ hb hpq hq rest _ _

theorem round_chain_gen (b : Spec.Res Spec.Value) (alts : List (Spec.Peg Spec.Rule))
    (last : Spec.Peg Spec.Rule) (hbody : (Spec.grammar st).body R = .choice (alts ++ [last])) (n : Nat) :
    roundOf st src toks R p n b = (chainTo (alts.map fun a => bx st src toks R p b n a) 0
      (bx st src toks R p b n last)).map (Spec.ruleRes (Spec.grammar st) src toks R p) := by
  simp only [roundOf, hbody, Spec.exec, execChoice_chain]
  rfl

end

theorem lt_of_solid {toks : alloc.vec.Vec token.Token} (he : EndsEof toks) {q : Usize} {node : tree.NodeId}
    (hsol : Solid toks (.Ok (some ⟨node, q⟩))) (hqle : q.val ≤ toks.val.length) :
    q.val < toks.val.length := by
  obtain ⟨h0, hl⟩ := he
  obtain ⟨hq0, hq1, hlay⟩ := hsol
  by_contra hc
  have hq : q.val - 1 = toks.val.length - 1 := by scalar_tac
  simp only [hq, hl, Spec.isLayoutKind] at hlay
  exact absurd hlay (by simp)

def TailSpec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (rest : List (Spec.Peg Spec.Rule)) (tail : Hit tree.NodeId → RuleFn) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) : Prop :=
  (∀ N q, pos.val < q → SeedsFit N seeds q) → ∀ (s : Parser) (left : Hit tree.NodeId) (lv : Spec.Node),
    Good toks s → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val → Means (viewOf s) left.value lv → pos.val < left.«end».val →
    left.«end».val ≤ toks.val.length → left.«end».val < toks.val.length →
    left.value.val < s.arena.nodes.val.length →
    Solid toks (.Ok (some left)) →
    tail left src s pos x ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n rest [.val (.node lv)] left.«end».val) f Q s r s' ⦄

theorem seed_then_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (b : Spec.Res Spec.Value) (pos x : Usize) (M : Memoized)
    (rest : List (Spec.Peg Spec.Rule)) (tail : Hit tree.NodeId → RuleFn) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (he : EndsEof toks) (hx : 0 < x.val) (hlt : ∀ t q', b = .ok t q' → pos.val < q') (hp : pos.val < toks.val.length) (hfit : SeedsFit (specRule M) seeds pos.val)
    (hT : TailSpec st toks src (addSeed seeds M pos.val b) pos x rest tail f Q) :
    AltSpec st toks src (addSeed seeds M pos.val b) pos (seedThen M tail) x
      (fun n => bx st (specSrc src) (specToks toks) (specRule M) pos.val b n
        (.seq (.ref (specRule M) :: rest))) f Q := by
  intro s hg hml hm hms
  have ht := hg.1
  have hl : pos.val < s.memo.val.length := by rw [hml]; exact hp
  have hseed := hm.2 pos.val hl M
  simp only [addSeed, and_self, ↓reduceIte] at hseed
  have hfits := hg.2 pos.val hl M
  have hsolid := hms pos.val hl M
  unfold seedThen
  rcases seedOk_cases hseed with ⟨hE, rfl⟩ | ⟨lv, node, q, hE, rfl, hmv⟩
  · step with parseLR_seeded M src s pos x hx hl (by rw [hE]; simp) as ⟨r1, s1, h1, h2⟩
    rw [hE] at h1
    simp only [memoRes] at h1
    subst h1
    subst s1
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e => simp [unbranch] at hcf
    | Continue val =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      step*
      subst_vars
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
        eventually_const (fun n => bx_seq_fail st _ _ _ _ _ n)⟩
  · rw [hE] at hfits
    have hsol := hsolid node q hE
    obtain ⟨hn0, -, hqle⟩ := hfits
    have hpq : pos.val < q.val := hlt _ _ rfl
    have hq' : q.val ≤ (specToks toks).length := by rw [specToks_length]; exact hqle
    step with parseLR_seeded M src s pos x hx hl (by rw [hE]; simp) as ⟨r1, s1, h1, h2⟩
    rw [hE] at h1
    simp only [memoRes] at h1
    subst h1
    subst s1
    step as ⟨cf, hcf⟩
    cases cf with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e => simp [unbranch] at hcf
    | Continue val =>
      simp only [unbranch, core.result.Result.Ok.injEq] at hcf
      subst hcf
      simp only []
      have hF : (fun n => bx st (specSrc src) (specToks toks) (specRule M) pos.val
          (.ok (.val (.node lv)) q.val) n (.seq (.ref (specRule M) :: rest))) =
          fun n => SQ st (specSrc src) (specToks toks) n rest [.val (.node lv)] q.val :=
        funext (fun n => bx_seq_ok st _ _ _ _ rest n _ q.val
          (fun t' q' h => by cases h; exact ⟨Nat.le_of_lt hpq, hq'⟩) hpq hq')
      rw [hF]
      exact hT (fun N q' hq' => SeedsFit.add_later _ hfit hq') s ⟨node, q⟩ lv hg hml hm hms hmv hpq hqle (lt_of_solid he hsol hqle) hn0 hsol

end seedbed_python.parser
