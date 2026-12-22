import Spec.TypeScript.EvalDepth
import Spec.TypeScript.EvalSettled
import Spec.TypeScript.JSDocRank
import Spec.TypeScript.Weight

namespace Spec.TypeScript.Initial.Ranks

variable {Out : Rule → Type}

def checked (d : Ranks) (g : Grammar Out) (r : Rule) : Bool :=
  match g r with
  | none => true
  | some body => guarded d g false body && (!d.strict r || advances d body)

variable {d : Ranks} {g : Grammar Out} (valid : ∀ r, d.checked g r = true)

include valid in
theorem runFrom_settled {src : Source} {depth : Nat} {r : Rule} {ctx : Context} {p : Nat}
    (entry : Option Nat)
    (hg : (g r).isSome = true) (hp : p ≤ src.length)
    (hd : weight d src.length p r < depth) :
    Settled src.length p (d.strict r) (runFrom g src depth entry r ctx p) := by
  induction depth generalizing entry r ctx p with
  | zero => exact False.elim (Nat.not_lt_zero _ hd)
  | succ n ih =>
    obtain ⟨body, hb⟩ := Option.isSome_iff_exists.mp hg
    have hc := valid r
    rw [checked, hb] at hc
    obtain ⟨ha, hx⟩ := Bool.and_eq_true_iff.mp hc
    simp only [runFrom, hb]
    let a := body.inJSDoc (jsdocEntry entry r p)
    have guard : guarded d g false a = true := (guarded_inJSDoc _ _ _ _ _).trans ha
    apply Settled.weaken (a := advances d a)
    · apply eval_settled _ ctx a guard (Nat.le_refl p) hp (by simp)
      intro s c q hs hle hq h
      exact ih _ hs hq (Nat.lt_of_lt_of_le (weight_lt d hle hq h) (Nat.le_of_lt_succ hd))
    · intro he
      simpa [a, advances_inJSDoc, he] using hx

include valid in
theorem run_settled {src : Source} {depth : Nat} {r : Rule} {ctx : Context} {p : Nat}
    (hg : (g r).isSome = true) (hp : p ≤ src.length)
    (hd : weight d src.length p r < depth) :
    Settled src.length p (d.strict r) (run g src depth r ctx p) :=
  runFrom_settled valid none hg hp hd

include valid in
theorem run_outcome {src : Source} {r : Rule} {ctx : Context} {p : Nat}
    (hg : (g r).isSome = true) (hp : p ≤ src.length) (depth : Nat) :
    run g src depth r ctx p = .fail .exhausted ∨
      run g src depth r ctx p = run g src (d.fuel src) r ctx p := by
  have ok := run_settled (ctx := ctx) valid hg hp (d.enough src p r)
  rcases Nat.le_total depth (d.fuel src) with h | h
  · by_cases he : run g src depth r ctx p = .fail .exhausted
    · exact .inl he
    exact .inr (run_mono h he).symm
  · right
    apply run_mono h
    intro he
    rw [he] at ok
    exact ok

include valid in
theorem run_progress {src : Source} {depth : Nat} {r : Rule} {ctx : Context} {p q : Nat}
    {v : Out r} {tr : Derivation} (hs : d.strict r = true) (hp : p ≤ src.length)
    (h : run g src depth r ctx p = .hit v q tr) : p < q ∧ q ≤ src.length := by
  have hg : (g r).isSome = true := by
    cases hb : g r with
    | some => rfl
    | none => cases depth <;> simp [run, runFrom, hb] at h
  have ok := run_settled (ctx := ctx) valid hg hp (d.enough src p r)
  have same := (run_outcome (ctx := ctx) valid hg hp depth).resolve_left (by simp [h])
  rw [← same, h] at ok
  exact ⟨ok.2.2 hs, ok.2.1⟩

end Spec.TypeScript.Initial.Ranks
