import Spec.TypeScript.Full.ReadGrowth
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.TemplateSpanRun

namespace Spec.TypeScript.Full

open Initial

def templateRest (target : TemplateTarget) (ctx : Context) (head : Token) (items : Items Node)
    (child : Nat → Reply Node) (fuel : Nat) : Reply Node :=
  match gatherThrough Node.isTemplateTail (fun p => cutReply p (child p)) items.span.stop fuel with
  | .fail why => .fail why
  | .hit xs stop tr => .hit (Node.template target ctx head (items.values ++ xs) stop) stop tr

variable {src : Source} {ctx : Context} {pos stop fuel : Nat} {target : TemplateTarget}
  {head : Token} {items : Items Node} {child : Nat → Reply Node} {value : Node} {tr : Derivation}
  {extra : Rule → Bool} {d : Nat}

theorem templateSpanProgress {src : Read.Input} :
    ArrayProgress src (Read.run (incremental extra) src d .template_span ctx) := by
  intro p v q first valid hit
  exact Read.incremental_progress (r := .template_span) rfl valid hit

theorem taggedTemplateSpanProgress {src : Read.Input} :
    ArrayProgress src (Read.run (incremental extra) src d .tagged_template_span ctx) := by
  intro p v q first valid hit
  exact Read.incremental_progress (r := .tagged_template_span) rfl valid hit

theorem templateTypeSpanProgress {src : Read.Input} :
    ArrayProgress src (Read.run (incremental extra) src d .template_type_span ctx) := by
  intro p v q first valid hit
  exact Read.incremental_progress (r := .template_type_span) rfl valid hit

theorem templateSpan_remaining (progress : ArrayProgress src child) (valid : pos ≤ src.length)
    (bound : src.length - pos < fuel + 1) (hit : child pos = .hit value stop tr) :
    src.length - stop < fuel := by
  obtain ⟨lt, le⟩ := progress valid hit
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt le) lt)
    (Nat.le_of_lt_succ bound)

private theorem templateGather_committed :
    gatherThrough Node.isTemplateTail (fun p => cutReply p (child p)) pos fuel ≠ .fail .miss := by
  induction fuel generalizing pos with
  | zero => simp [gatherThrough]
  | succ fuel ih =>
    rw [gatherThrough]
    cases child pos with
    | fail why => cases why <;> simp [cutReply]
    | hit v q first =>
      simp only [show cutReply pos (.hit v q first) = .hit v q first by rfl]
      split
      · simp
      split
      · simp
      cases hg : gatherThrough Node.isTemplateTail (fun p => cutReply p (child p)) q fuel with
      | hit => simp
      | fail why =>
        cases why <;> simp
        exact ih (pos := q) hg

theorem templateRest_committed : templateRest target ctx head items child fuel ≠ .fail .miss := by
  unfold templateRest
  cases hg : gatherThrough Node.isTemplateTail (fun p => cutReply p (child p)) items.span.stop fuel with
  | hit => simp
  | fail why =>
    cases why <;> simp
    exact templateGather_committed hg

theorem templateRest_succ (progress : ArrayProgress src child)
    (valid : items.span.stop ≤ src.length) (fuel : Nat) :
    templateRest target ctx head items child (fuel + 1) =
      match cutReply items.span.stop (child items.span.stop) with
      | .fail why => .fail why
      | .hit v q first =>
        if v.isTemplateTail then
          .hit (Node.template target ctx head (items.values ++ [v]) q) q first
        else
          prependReply first (templateRest target ctx head (pushArray items v q false) child fuel) := by
  rw [templateRest, gatherThrough]
  cases hit : child items.span.stop with
  | fail why => cases why <;> rfl
  | hit v q first =>
    have lt := (progress valid hit).1
    simp only [show cutReply items.span.stop (.hit v q first) = .hit v q first by rfl,
      ite_eq_right (Nat.not_le_of_lt lt)]
    by_cases last : v.isTemplateTail = true
    · simp only [ite_eq_left last]
    simp only [ite_eq_right last, templateRest, pushArray]
    cases gatherThrough Node.isTemplateTail (fun p => cutReply p (child p)) q fuel with
    | fail => rfl
    | hit => simp [prependReply]

theorem templateRest_hit (hit : templateRest target ctx head items child fuel = .hit value stop tr) :
    ∃ (init : List Node) (last : Node),
      value = Node.template target ctx head (items.values ++ (init ++ [last])) stop ∧
      (∀ x ∈ init, x.isTemplateTail = false) ∧ last.isTemplateTail = true := by
  unfold templateRest at hit
  split at hit
  · contradiction
  next xs q first hg =>
    cases hit
    obtain ⟨init, last, rfl, mid, done⟩ := (gatherThrough_hit_iff.mp hg).2.last_done
    exact ⟨init, last, rfl, mid, done⟩

end Spec.TypeScript.Full
