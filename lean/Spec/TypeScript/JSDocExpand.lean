import Spec.TypeScript.JSDocReader

namespace Spec.TypeScript.Initial.Doc

def origin (t : Token) : Nat :=
  match t.leading with
  | [] => t.span.start
  | h :: _ => h.span.start

private theorem origin_eq {src : Source} {pos : Nat} {t : Token}
    (hv : t.ValidAt src.length pos) : origin t = pos := by
  have cov := hv.1
  unfold Token.spans at cov
  unfold origin
  cases h : t.leading <;> rw [h] at cov <;> exact cov.1

theorem same_start {src : Source} {pos : Nat} {a b : Token} {g : Goal} {m : Mode}
    (first : Initial.scan src pos .normal m = .ok a)
    (other : Initial.scan src pos g m = .ok b) (ng : g ≠ .jsxChild) :
    a.span.start = b.span.start := by
  simp only [Initial.scan, scanLeading, ng, ↓reduceIte,
    show Goal.normal ≠ .jsxChild by decide] at first other
  by_cases bad : src.length < pos
  · rw [ite_eq_left bad] at first
    contradiction
  rw [ite_eq_right bad] at first other
  cases hl : leading src pos with
  | error => rw [hl] at first; contradiction
  | ok pair =>
    obtain ⟨items, start⟩ := pair
    simp only [hl] at first other
    split at first
    · contradiction
    cases first
    split at other
    · contradiction
    cases other
    rfl

def expandToken (src : Source) (mode : Mode) (t : Token) : List Token :=
  if t.goal = .jsxChild then [t] else
  match Initial.scan src (origin t) .normal mode with
  | .error _ => [t]
  | .ok first =>
    if first.span.start < t.span.start then
      match Initial.scan src first.span.stop t.goal mode with
      | .error _ => [t]
      | .ok raw => [first, raw]
    else [t]

theorem expand_plain {src : Source} {pos : Nat} {goal : Goal} {mode : Mode} {t : Token}
    (h : Initial.scan src pos goal mode = .ok t) : expandToken src mode t = [t] := by
  obtain ⟨hv, hg, _⟩ := scan_valid h
  unfold expandToken
  rw [hg, origin_eq (src := src) hv]
  split
  · rfl
  next ng =>
    cases hs : Initial.scan src pos .normal mode with
    | error => rfl
    | ok first => simp only [same_start hs h ng, Nat.lt_irrefl, ↓reduceIte]

private theorem start_ge {n pos : Nat} {t : Token} (hv : t.ValidAt n pos) : pos ≤ t.span.start := by
  have cov := hv.1
  unfold Token.spans at cov
  generalize t.leading.map Trivia.span = ls at cov
  clear hv
  induction ls generalizing pos with
  | nil => exact Nat.le_of_eq cov.1.symm
  | cons _ _ ih => exact Nat.le_trans cov.2.1 (ih cov.2.2)

theorem expand_empty {src : Source} {mode : Mode} {t : Token}
    (h : t.leading = []) : expandToken src mode t = [t] := by
  have ho : origin t = t.span.start := by simp [origin, h]
  rw [expandToken, ho]
  split
  · rfl
  cases he : Initial.scan src t.span.start .normal mode with
  | error => rfl
  | ok first =>
    have ge := start_ge (scan_valid he).1
    simp only [ite_eq_right (Nat.not_lt.mpr ge)]

private theorem origin_star {src : Source} {pos : Nat} {star t : Token}
    (hv : star.ValidAt src.length pos) (br : star.precedingLineBreak = true) :
    origin (withAsterisk (some star, t)) = pos := by
  have start := origin_eq (src := src) hv
  cases h : star.leading with
  | nil => simp [Token.precedingLineBreak, h] at br
  | cons => simpa [origin, withAsterisk, h] using start

theorem expand_read {src : Source} {pos : Nat} {goal : Goal} {d : Reader} {x : Packet}
    (h : d.read src pos goal = .ok x) : expandToken src d.mode x.logical = x.tokens := by
  obtain ⟨pre, hs⟩ := Reader.read_hit h
  rcases x with ⟨_ | star, raw⟩
  · exact expand_plain hs
  · have ng : goal ≠ .jsxChild := by
      intro yes
      simp [yes] at pre
    have present : d.star src pos = some star := (pre.trans (ite_eq_right ng)).symm
    obtain ⟨front, hk, br⟩ := Reader.star_hit present
    obtain ⟨valid, _, _⟩ := scan_valid front
    have width : star.span.start < star.span.stop := by simpa [hk] using valid.2.2
    have rawRead : Initial.scan src star.span.stop goal d.mode = .ok raw := hs
    obtain ⟨hv, hg, _⟩ := scan_valid rawRead
    have gap := Nat.lt_of_lt_of_le width (start_ge hv)
    change expandToken src d.mode (withAsterisk (some star, raw)) = [star, raw]
    have first := origin_star (src := src) (t := raw) valid br
    rw [expandToken, first, front]
    simp only [withAsterisk, hg, ng, gap, rawRead, ↓reduceIte]

def expandTrace (src : Source) (mode : Mode) (tr : Derivation) : Derivation :=
  { tr with tokens := tr.tokens.flatMap (expandToken src mode) }

def expand {α : Type} (src : Source) (mode : Mode) : Reply α → Reply α
  | .fail why => .fail why
  | .hit value stop tr => .hit value stop (expandTrace src mode tr)

theorem expand_append (src : Source) (mode : Mode) (a b : Derivation) :
    expandTrace src mode (a.append b) =
      (expandTrace src mode a).append (expandTrace src mode b) := by
  simp [expandTrace, Derivation.append]

theorem expand_bind {α β : Type} (src : Source) (mode : Mode)
    (first : Reply α) (next : α → Nat → Reply β) :
    expand src mode (bindReply first next) =
      bindReply (expand src mode first) (fun x p => expand src mode (next x p)) := by
  cases first with
  | fail => rfl
  | hit x p tr =>
    cases h : next x p <;> simp only [expand, bindReply, h, expand_append]

end Spec.TypeScript.Initial.Doc
