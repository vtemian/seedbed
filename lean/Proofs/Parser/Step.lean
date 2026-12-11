import Proofs.Parser.Pass
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def Shaped : Spec.Res Spec.Value → Prop
  | .ok (.val _) _ => True
  | .fail => True
  | .error => True
  | _ => False

def resOf : Spec.Outcome Spec.Value → Spec.Res Spec.Value
  | .matched v q => .ok (.val v) q
  | .noMatch => .fail
  | .error => .error

theorem growLoop_shaped {round : Spec.Res Spec.Value → Option (Spec.Res Spec.Value)}
    (hr : ∀ b r, round b = some r → Shaped r) :
    ∀ k best e res, Spec.growLoop round k best e = some res → Shaped best → Shaped res
  | 0, _, _, _, h, _ => by simp [Spec.growLoop] at h
  | k + 1, best, e, res, h, hb => by
    simp only [Spec.growLoop] at h
    cases hround : round best with
    | none => simp [hround] at h
    | some r =>
      have hs := hr best r hround
      simp only [hround, Option.bind_some] at h
      match r, hs with
      | .ok t q, hs =>
        simp only [] at h
        split at h
        · exact growLoop_shaped hr k _ _ _ h hs
        · cases h; exact hb
      | .fail, _ => cases h; exact hb
      | .error, _ => cases h; trivial

theorem ruleRes_shaped {X : Type} (g : Spec.Grammar (Spec.Rule X) Spec.Value) (toks : List Spec.Tok)
    (r : Spec.Rule X) (p : Nat) (x : Spec.Res Spec.Value) : Shaped (Spec.ruleRes g toks r p x) := by
  cases x <;> trivial

theorem run_shaped {X : Type} [DecidableEq X] (g : Spec.Grammar (Spec.Rule X) Spec.Value)
    (src : List Nat) (toks : List Spec.Tok) :
    ∀ n p r res, Spec.run g src toks n p r = some res → Shaped res
  | 0, _, _, _, h => by simp [Spec.run] at h
  | n + 1, p, r, res, h => by
    simp only [Spec.run] at h
    split at h
    · refine growLoop_shaped (fun b x hx => ?_) _ _ _ _ h trivial
      obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact ruleRes_shaped _ _ _ _ _
    · obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ruleRes_shaped _ _ _ _ _

theorem run_of_parseRule {X : Type} [DecidableEq X] {g : Spec.Grammar (Spec.Rule X) Spec.Value}
    {src : List Nat} {toks : List Spec.Tok} {n p : Nat} {r : Spec.Rule X}
    {o : Spec.Outcome Spec.Value} (h : Spec.parseRule g src toks n r p = some o) :
    Spec.run g src toks n p r = some (resOf o) := by
  obtain ⟨res, hres, ho⟩ := Option.map_eq_some_iff.mp h
  rw [hres]
  have hs := run_shaped g src toks n p r res hres
  subst ho
  match res, hs with
  | .ok (.val v) q, _ => rfl
  | .fail, _ => rfl
  | .error, _ => rfl

theorem parseRule_of_run {X : Type} [DecidableEq X] {g : Spec.Grammar (Spec.Rule X) Spec.Value}
    {src : List Nat} {toks : List Spec.Tok} {n p : Nat} {r : Spec.Rule X}
    (h : Spec.run g src toks n p r = none) : Spec.parseRule g src toks n r p = none := by
  simp [Spec.parseRule, h]

theorem run_none_of_parseRule {X : Type} [DecidableEq X] {g : Spec.Grammar (Spec.Rule X) Spec.Value}
    {src : List Nat} {toks : List Spec.Tok} {n p : Nat} {r : Spec.Rule X}
    (h : Spec.parseRule g src toks n r p = none) : Spec.run g src toks n p r = none := by
  simpa [Spec.parseRule] using h

def Solid (toks : alloc.vec.Vec token.Token) :
    core.result.Result (Option (Hit tree.NodeId)) error.ParseError → Prop
  | .Ok (some hit) => 0 < hit.«end».val ∧ ∃ h : hit.«end».val - 1 < toks.val.length,
    Spec.isLayoutKind (toks.val[hit.«end».val - 1]).kind = false
  | .Ok none => True
  | .Err _ => True

def MemoSolid (toks : alloc.vec.Vec token.Token) (memo : List MemoRow) : Prop :=
  ∀ i (h : i < memo.length) rule node e, memoAt memo[i] rule = .Matched node e →
    Solid toks (.Ok (some ⟨node, e⟩))

abbrev RuleFn := Slice U8 → Parser → Usize → Usize →
  Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser)

def RulePost {X : Type} [DecidableEq X] (st : Spec.Stubs X) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (rule : Spec.Rule X) (pos : Usize) (fuel : Nat) (s : Parser)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧ Solid toks r ∧
    MemoCorrect st (specSrc src) (specToks toks) seeds s'.nodes.val s'.memo.val ∧
    Agrees st (specSrc src) (specToks toks) rule pos.val fuel s'.nodes.val r ∧
    MemoSolid toks s'.memo.val

def RuleSpec {X : Type} [DecidableEq X] (st : Spec.Stubs X) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (seeds : Seeds) (rule : Spec.Rule X) (f : RuleFn) (b : Usize) : Prop :=
  ∀ s pos, Good toks s → pos.val ≤ toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds s.nodes.val s.memo.val →
    MemoSolid toks s.memo.val →
    f src s pos b ⦃ r s' => RulePost st toks src seeds rule pos (b.val / 2) s r s' ⦄

end seedbed_python.parser
