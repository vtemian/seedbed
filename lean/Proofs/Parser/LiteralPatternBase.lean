import Proofs.Parser.AltChain
import Proofs.Parser.AtomProds
import Proofs.Parser.Factor
import Proofs.Parser.StarNamedExpressions
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def QV (pos : Usize) (T : Spec.Node → Spec.PTree Spec.Value) (nodes : View) (t : Spec.PTree Spec.Value)
    (hit : Hit tree.NodeId) : Prop :=
  ∃ v, t = T v ∧ Means nodes hit.value v ∧ pos.val < hit.«end».val

def signedAlone : Spec.Peg Spec.Rule :=
  .seq [.ref .signed_number, .notAhead (.choice [.tok .Plus, .tok .Minus])]

def nf2K (toks : List Spec.Tok) : Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q =>
    if Spec.kindAt toks q = some .Plus ∨ Spec.kindAt toks q = some .Minus then some .fail
    else some (.ok (.seq [t, .empty]) q)
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem nf2_eq (p n : Nat) (N : Spec.Rule) :
    cx st src toks p n (.seq [.ref N, .notAhead (.choice [.tok .Plus, .tok .Minus])]) =
      (Spec.run (Spec.grammar st) src toks n [] p N).bind (nf2K toks) := by
  simp only [cx, Spec.exec, Spec.execSeq, Spec.seedFor]
  simp only [reduceCtorEq, ↓reduceIte]
  congr 1
  funext res
  cases res with
  | ok t q =>
    by_cases h1 : Spec.kindAt toks q = some .Plus
    · simp [nf2K, h1, Spec.Peg.isCut, Spec.notAheadRes, execChoice_cons, execChoice_nil, chooseNext, Spec.exec]
    · by_cases h2 : Spec.kindAt toks q = some .Minus
      · simp [nf2K, h2, Spec.Peg.isCut, Spec.notAheadRes, execChoice_cons, execChoice_nil, chooseNext, Spec.exec]
      · simp [nf2K, h1, h2, Spec.Peg.isCut, Spec.notAheadRes, execChoice_cons, execChoice_nil, chooseNext, Spec.exec]
  | fail => simp [nf2K]
  | cutFail => simp [nf2K]
  | error => simp [nf2K]

end

def notFollowed2Fn (fN : RuleFn) : RuleFn := fun src s pos x => do
  let (r, s1) ← fN src s pos x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none =>
      let r1 ← no_match tree.NodeId
      ok (r1, s1)
    | some hit =>
      let b ← parser.«at» s1 hit.«end» token.TokenKind.Plus
      if b
      then
        let r1 ← no_match tree.NodeId
        ok (r1, s1)
      else
        let b1 ← parser.«at» s1 hit.«end» token.TokenKind.Minus
        if b1
        then
          let r1 ← no_match tree.NodeId
          ok (r1, s1)
        else ok (core.result.Result.Ok val, s1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem plus_kind' (k' : token.TokenKind) :
    k'.read_discriminant = token.TokenKind.Plus.read_discriminant ↔ k' = .Plus := by
  cases k' <;> simp [token.TokenKind.read_discriminant]

theorem minus_kind' (k' : token.TokenKind) :
    k'.read_discriminant = token.TokenKind.Minus.read_discriminant ↔ k' = .Minus := by
  cases k' <;> simp [token.TokenKind.read_discriminant]

theorem not_followed2_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (fN : RuleFn)
    (f : Nat) (hfit : SeedsFit .signed_number seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length) (hf : f ≤ y.val / 2)
    (hT : RuleSpec st toks src .signed_number fN y) :
    AltSpec st toks src seeds pos (notFollowed2Fn fN) y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n signedAlone) f
      (QV pos (fun v => .seq [.val (.node v), .empty])) := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n signedAlone) =
      fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .signed_number).bind
        (nf2K (specToks toks)) := funext (fun n => nf2_eq st _ _ pos.val n .signed_number)
  rw [hF]
  unfold notFollowed2Fn
  step with hT seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  have hAg := agrees_fuel_le st _ _ .signed_number _ _ hf _ g6
  have hAA := agree_of_agrees hAg (Q := fun _ _ => True) (fun _ _ _ => trivial)
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      subst_vars
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax _ => exact eventually_bind hAA (eventually_const (fun _ => rfl))
      | TooDeep o =>
        show ((Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] pos.val .signed_number).bind _) = none
        rw [show Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] pos.val .signed_number = none
          from hAA]
        rfl
      | TooLarge => exact hAA
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hAA (eventually_const (fun _ => rfl))⟩
    | some hit =>
      simp only []
      obtain ⟨v, hsa, hmv⟩ := g6
      have hev := ev_run hsa
      have hlt0 : pos.val < hit.«end».val :=
        specAns_adv st _ _ .signed_number pos.val _ _ (by decide) (by simp [specToks]; scalar_tac) hsa
      step with at_kind_spec s1 hit.«end» .Plus plus_kind' as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        have hk' := kindAt_of_at _ s1 hit.«end».val .Plus g1.1 hlt hkk
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hev (eventually_const (fun n => by
          simp [resOf, nf2K, hk']))⟩
      · rename_i hb
        have hk' := kindAt_of_not_at _ s1 hit.«end».val .Plus g1.1 (fun h => hb (hbb.mpr h))
        step with at_kind_spec s1 hit.«end» .Minus minus_kind' as ⟨bb2, hbb2⟩
        split
        · rename_i hb2
          obtain ⟨hlt, hkk⟩ := hbb2.mp hb2
          have hk2 := kindAt_of_at _ s1 hit.«end».val .Minus g1.1 hlt hkk
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind hev (eventually_const (fun n => by
            simp [resOf, nf2K, hk2]))⟩
        · rename_i hb2
          have hk2 := kindAt_of_not_at _ s1 hit.«end».val .Minus g1.1 (fun h => hb2 (hbb2.mpr h))
          simp only [WP.spec_ok]
          refine ⟨g1, g2, g3, g4, ⟨g5, g7⟩, .seq [.val (.node v), .empty], ?_, ⟨v, rfl, hmv, hlt0⟩⟩
          exact eventually_bind hev (eventually_const (fun n => by simp [resOf, nf2K, hk', hk2]))

theorem agree_of_agrees_adv {st : Spec.Stubs} {src : List Nat}
    {toks : List Spec.Tok} {R : Spec.Rule} {q f : Nat} {nodes : View}
    {res : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (hadv : Spec.Rule.advances R = true) (hp : q ≤ toks.length)
    (h : Agrees st src toks R q f nodes res) :
    Agree (fun n => Spec.run (Spec.grammar st) src toks n [] q R) f
      (fun t hit => ∃ v, t = .val (.node v) ∧ Means nodes hit.value v ∧ q < hit.«end».val)
      nodes.Big res := by
  match res, h with
  | .Ok none, h => exact ev_run h
  | .Ok (some hit), ⟨v, h1, h2⟩ =>
    exact ⟨_, ev_run h1, v, rfl, h2, specAns_adv st src toks R q hit.«end».val _ hadv hp h1⟩
  | .Err (.InvalidSyntax _), h => exact ev_run h
  | .Err (.TooDeep _), h => exact run_none_of_parseRule h
  | .Err .TooLarge, h => exact h

theorem ref_qv_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (N : Spec.Rule) (fN : RuleFn) (pos y : Usize) (f : Nat) (hadv : Spec.Rule.advances N = true)
    (hfit : SeedsFit N seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hf : f ≤ y.val / 2) (hT : RuleSpec st toks src N fN y) :
    AltSpec st toks src seeds pos fN y (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt N)) f
      (QV pos (fun v => .seq [.val (.node v)])) := by
  intro s hg hml hm hms
  refine WP.spec_mono (hT seeds s pos he hfit hg hp hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨c1, c2, c3, c4, c5, c6, c7⟩
  have hA := agree_tail (k := fun tr => .seq [tr])
    (Q' := fun t hit => QV pos (fun v => .seq [.val (.node v)]) (viewOf s1) t hit)
    (agree_of_agrees_adv hadv (by simp [specToks]; scalar_tac) (agrees_fuel_le st _ _ N _ _ hf _ c6))
    (fun t hit ⟨v, htv, hmv, hl⟩ => ⟨v, by rw [htv], hmv, hl⟩)
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt N)) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val N).bind
        (tailRes (fun tr => .seq [tr])) := funext (fun n => passX st _ _ pos.val n N)
  rw [← hF] at hA
  exact ⟨c1, c2, c3, c4, IfOk.and c5 c7, hA⟩

end seedbed_python.parser
