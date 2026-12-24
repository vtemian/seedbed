import Spec.TypeScript.Lexical.Conflict
import Spec.TypeScript.Lexical.JsxDelimiter
import Spec.TypeScript.Lexical.ScalarBounds

namespace Spec.TypeScript

inductive JsxSpace where
  | horizontal | multiline | text
  deriving DecidableEq, Repr

def JsxSpace.add (state : JsxSpace) (pos value : Nat) : JsxSpace :=
  if state = .text then .text
  else if value ∈ lineTerminatorCodes.map Prod.snd then .multiline
  else if value ∈ whiteSpaceCodes ∨ (pos = 0 ∧ value < 0x10000) then state
  else .text

def jsxTextStep (src : Source) (pos : Nat) : Except Diagnostic (Option (Nat × Nat)) :=
  match sourceCharacter src pos with
  | .error d => .error d
  | .eof => .ok none
  | .scalar value next =>
    if value = 123 then .ok none
    else if value = 60 then
      if (conflictMarker src pos).isSome then .error ⟨.conflictMarker, pos⟩ else .ok none
    else if value = 62 then .error ⟨.unexpectedJsxGreater, pos⟩
    else if value = 125 then .error ⟨.unexpectedJsxRightBrace, pos⟩
    else .ok (some (value, next))

theorem jsxTextStep_some {src : Source} {pos value next : Nat} :
    jsxTextStep src pos = .ok (some (value, next)) ↔
      sourceCharacter src pos = .scalar value next ∧ value ∉ [123, 60, 62, 125] := by
  unfold jsxTextStep
  split <;> simp_all <;> grind

theorem jsxTextStep_valid {src : Source} {pos value next : Nat}
    (h : jsxTextStep src pos = .ok (some (value, next))) : pos < next ∧ next ≤ src.length := by
  obtain ⟨hl, hh, _⟩ := sourceCharacter_bounds (jsxTextStep_some.mp h).1
  exact ⟨hl, hh⟩

theorem jsxTextStep_none {src : Source} {pos : Nat} :
    jsxTextStep src pos = .ok none ↔ sourceCharacter src pos = .eof ∨
      ∃ next, sourceCharacter src pos = .scalar 123 next ∨
        sourceCharacter src pos = .scalar 60 next ∧ conflictMarker src pos = none := by
  unfold jsxTextStep
  cases sourceCharacter src pos <;> cases conflictMarker src pos <;> simp <;> grind

def jsxTextRun (src : Source) (pos : Nat) (state : JsxSpace) : Except Diagnostic (Nat × JsxSpace) :=
  match _h : jsxTextStep src pos with
  | .error d => .error d
  | .ok none => .ok (pos, state)
  | .ok (some (value, next)) => jsxTextRun src next (state.add pos value)
termination_by src.length - pos
decreasing_by
  obtain ⟨hl, hh⟩ := jsxTextStep_valid _h
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hl hh) hl

structure JsxText where
  span : Span
  allWhiteSpaces : Bool
  deriving DecidableEq, Repr

def jsxText (src : Source) (pos : Nat) : Except Diagnostic (Option JsxText) :=
  match jsxDelimiter src pos with
  | some _ => .ok none
  | none =>
    match jsxTextRun src pos .horizontal with
    | .error d => .error d
    | .ok (stop, state) =>
      if stop = pos then .ok none else .ok (some ⟨⟨pos, stop⟩, state == .multiline⟩)

inductive JsxSteps (src : Source) : Nat → JsxSpace → Nat → JsxSpace → List Nat → Prop
  | nil {pos state} : JsxSteps src pos state pos state []
  | cons {pos state value next stop final vs} : jsxTextStep src pos = .ok (some (value, next)) →
      JsxSteps src next (state.add pos value) stop final vs →
      JsxSteps src pos state stop final (value :: vs)

variable {src : Source} {pos stop : Nat} {state final : JsxSpace} {vs : List Nat} {d : Diagnostic}

private theorem jsxTextRun_result (src : Source) (pos : Nat) (state : JsxSpace) :
    match jsxTextRun src pos state with
    | .ok (stop, final) => ∃ vs, JsxSteps src pos state stop final vs ∧ jsxTextStep src stop = .ok none
    | .error d => ∃ last s vs, JsxSteps src pos state last s vs ∧ jsxTextStep src last = .error d := by
  fun_induction jsxTextRun src pos state
  case case1 p s e h => exact ⟨p, s, [], .nil, h⟩
  case case2 p s h => exact ⟨[], .nil, h⟩
  case case3 p s v n h ih =>
    cases hr : jsxTextRun src n (s.add p v) with
    | error =>
      rw [hr] at ih
      obtain ⟨last, st, rest, hs, he⟩ := ih
      exact ⟨last, st, v :: rest, .cons h hs, he⟩
    | ok pair =>
      obtain ⟨last, st⟩ := pair
      rw [hr] at ih
      obtain ⟨rest, hs, he⟩ := ih
      exact ⟨v :: rest, .cons h hs, he⟩

theorem jsxTextRun_ok : jsxTextRun src pos state = .ok (stop, final) ↔
    ∃ vs, JsxSteps src pos state stop final vs ∧ jsxTextStep src stop = .ok none := by
  constructor
  · intro h
    have hr := jsxTextRun_result src pos state
    rw [h] at hr
    exact hr
  · rintro ⟨vs, hs, he⟩
    induction hs with
    | nil => rw [jsxTextRun, he]
    | cons h _ ih => rw [jsxTextRun, h]; exact ih he

theorem JsxSteps.error (h : JsxSteps src pos state stop final vs) (he : jsxTextStep src stop = .error d) :
    jsxTextRun src pos state = .error d := by
  induction h with
  | nil => rw [jsxTextRun, he]
  | cons h _ ih => rw [jsxTextRun, h]; exact ih he

theorem jsxText_error : jsxText src pos = .error d ↔
    jsxDelimiter src pos = none ∧
    ∃ last s vs, JsxSteps src pos .horizontal last s vs ∧ jsxTextStep src last = .error d := by
  constructor
  · intro h
    unfold jsxText at h
    split at h
    · contradiction
    next hd =>
      split at h
      next e he =>
        cases h
        have hr := jsxTextRun_result src pos .horizontal
        rw [he] at hr
        exact ⟨hd, hr⟩
      · split at h <;> contradiction
  · rintro ⟨hd, last, s, vs, hs, he⟩
    simp [jsxText, hd, hs.error he]

theorem JsxSteps.bounds (h : JsxSteps src pos state stop final vs) :
    pos = stop ∨ pos < stop ∧ stop ≤ src.length := by
  induction h with
  | nil => exact .inl rfl
  | cons hs _ ih =>
    obtain ⟨hl, hh⟩ := jsxTextStep_valid hs
    grind

theorem JsxSteps.excludes (h : JsxSteps src pos state stop final vs) :
    ∀ v ∈ vs, v ∉ [123, 60, 62, 125] := by
  induction h with
  | nil => simp
  | cons hs _ ih => exact List.forall_mem_cons.mpr ⟨(jsxTextStep_some.mp hs).2, ih⟩

theorem jsxText_some {t : JsxText} : jsxText src pos = .ok (some t) ↔
    jsxDelimiter src pos = none ∧ t.span.start = pos ∧ pos < t.span.stop ∧
      ∃ final vs, JsxSteps src pos .horizontal t.span.stop final vs ∧
        jsxTextStep src t.span.stop = .ok none ∧ t.allWhiteSpaces = (final == .multiline) := by
  constructor
  · intro h
    unfold jsxText at h
    split at h
    · cases h
    next hd =>
      split at h
      · cases h
      next stop final hr =>
        split at h
        · cases h
        next hn =>
          cases h
          obtain ⟨vs, hs, he⟩ := jsxTextRun_ok.mp hr
          have hl := (hs.bounds.resolve_left (Ne.symm hn)).1
          exact ⟨hd, rfl, hl, final, vs, hs, he, rfl⟩
  · obtain ⟨⟨start, stop⟩, flag⟩ := t
    rintro ⟨hd, hs, hp, final, vs, steps, he, hf⟩
    dsimp only at hs hp hf steps he
    simp [jsxText, hd, jsxTextRun_ok.mpr ⟨vs, steps, he⟩, Nat.ne_of_gt hp, hs, hf]

theorem jsxText_valid {t : JsxText} (h : jsxText src pos = .ok (some t)) :
    t.span.start = pos ∧ pos < t.span.stop ∧ t.span.stop ≤ src.length ∧
      jsxTextStep src t.span.stop = .ok none := by
  obtain ⟨_, hs, hp, _, _, steps, he, _⟩ := jsxText_some.mp h
  exact ⟨hs, hp, (steps.bounds.resolve_left (Nat.ne_of_lt hp)).2, he⟩

theorem JsxSteps.multiline_iff (h : JsxSteps src pos state stop final vs) (hp : 0 < pos) :
    final = .multiline ↔ state ≠ .text ∧
      (∀ v ∈ vs, v ∈ whiteSpaceCodes ∨ v ∈ lineTerminatorCodes.map Prod.snd) ∧
      (state = .multiline ∨ ∃ v ∈ vs, v ∈ lineTerminatorCodes.map Prod.snd) := by
  induction h with
  | nil => simp; grind
  | @cons p s v n _ _ _ hs _ ih =>
    rw [ih (Nat.lt_trans hp (jsxTextStep_valid hs).1)]
    simp only [JsxSpace.add, Nat.ne_of_gt hp, false_and, or_false, List.forall_mem_cons]
    grind

theorem jsxText_whitespace {t : JsxText} (hp : 0 < pos) (h : jsxText src pos = .ok (some t)) :
    ∃ final vs, JsxSteps src pos .horizontal t.span.stop final vs ∧
      (t.allWhiteSpaces = true ↔
        (∀ v ∈ vs, v ∈ whiteSpaceCodes ∨ v ∈ lineTerminatorCodes.map Prod.snd) ∧
        ∃ v ∈ vs, v ∈ lineTerminatorCodes.map Prod.snd) := by
  obtain ⟨_, _, _, final, vs, hs, _, hf⟩ := jsxText_some.mp h
  refine ⟨final, vs, hs, ?_⟩
  simpa [hf] using hs.multiline_iff hp

end Spec.TypeScript
