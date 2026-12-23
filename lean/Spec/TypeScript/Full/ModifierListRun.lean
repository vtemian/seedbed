import Spec.TypeScript.Full.ModifierListEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos d start stop fuel : Nat} {r : Rule}
  {tr : Derivation} {value : Node} {values : List Node}

def startsStatic (src : Source) (pos : Nat) (mode : Mode) : Bool :=
  match scan src pos .normal mode with
  | .error _ => false
  | .ok t => t.kind == .kwStatic

def nonStaticModifierReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwStatic then .fail .miss
    else run grammar src d .modifier ctx pos

def modifierRest (src : Source) (ctx : Context) (pos d start : Nat) (values : List Node)
    (fuel : Nat) : Reply (Items Node) :=
  match gather (fun q => nonStaticModifierReply src ctx q d) pos fuel with
  | .fail reason => .fail reason
  | .hit xs next tr => .hit ⟨⟨start, next⟩, values ++ xs, false⟩ next tr

def modifierChunkReply (src : Source) (ctx : Context) (pos d start : Nat)
    (values : List Node) : Reply (Items Node) :=
  match run grammar src d .modifier ctx pos with
  | .fail reason => .fail reason
  | .hit head next first =>
    prependReply first (modifierRest src ctx next d start (values ++ [head]) (src.length - next + 1))

def modifierTail (src : Source) (ctx : Context) (pos d start : Nat)
    (values : List Node) : Reply (Items Node) :=
  choiceReply (modifierChunkReply src ctx pos d start values)
    (.hit ⟨⟨start, pos⟩, values, false⟩ pos {})

def modifierListReply (src : Source) (ctx : Context) (pos d : Nat) : Reply (Items Node) :=
  markReply .modifier_list "keywords" pos
    (match modifierChunkReply src ctx pos d pos [] with
    | .fail reason => .fail reason
    | .hit items next tr =>
      if startsStatic src pos ctx.mode then .hit items next tr
      else prependReply tr (modifierTail src ctx next d pos items.values))

theorem eval_nonStaticModifier :
    eval src (run grammar src d) ctx pos (nonStaticModifier (r := r)) =
      nonStaticModifierReply src ctx pos d := by
  rw [nonStaticModifier, eval, eval, eval, eval, nonStaticModifierReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .kwStatic
    · simp [hk]
    · have h : (t.kind != .kwStatic) = true := by simp [hk]
      simp only [h, ↓reduceIte, eval_ref, ite_eq_right hk]
      cases run grammar src d .modifier ctx pos <;> rfl

theorem nonStaticModifier_progress
    (hit : nonStaticModifierReply src ctx pos d = .hit value stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  unfold nonStaticModifierReply at hit
  split at hit
  · contradiction
  next t hs =>
    split at hit
    · contradiction
    · have h := (scan_valid hs).1.1.bounds
      exact Ranks.run_progress grammar_checked (r := .modifier) rfl (Nat.le_trans h.1 h.2) hit

theorem nonStaticModifier_remaining (bound : src.length - pos < fuel + 1)
    (hit : nonStaticModifierReply src ctx pos d = .hit value stop tr) :
    src.length - stop < fuel := by
  obtain ⟨lt, le⟩ := nonStaticModifier_progress hit
  exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le lt le) lt)
    (Nat.le_of_lt_succ bound)

theorem modifierRest_succ (fuel : Nat) :
    modifierRest src ctx pos d start values (fuel + 1) =
      match nonStaticModifierReply src ctx pos d with
      | .fail .miss => .hit ⟨⟨start, pos⟩, values, false⟩ pos {}
      | .fail reason => .fail reason
      | .hit value next first =>
        prependReply first (modifierRest src ctx next d start (values ++ [value]) fuel) := by
  rw [modifierRest, gather]
  cases hs : nonStaticModifierReply src ctx pos d with
  | fail reason => cases reason <;> simp
  | hit value next first =>
    have lt := (nonStaticModifier_progress hs).1
    simp only [ite_eq_right (Nat.not_le_of_lt lt), modifierRest]
    cases gather (fun q => nonStaticModifierReply src ctx q d) next fuel <;>
      simp [prependReply]

theorem modifierRest_committed : modifierRest src ctx pos d start values fuel ≠ .fail .miss := by
  induction fuel generalizing pos values with
  | zero => simp [modifierRest, gather]
  | succ fuel ih =>
    rw [modifierRest_succ]
    cases nonStaticModifierReply src ctx pos d with
    | fail reason => cases reason <;> simp
    | hit value next first =>
      cases h : modifierRest src ctx next d start (values ++ [value]) fuel with
      | hit => simp [prependReply]
      | fail reason =>
        cases reason <;> simp [prependReply]
        exact ih (pos := next) (values := values ++ [value]) h

theorem modifierTail_committed : modifierTail src ctx pos d start values ≠ .fail .miss := by
  unfold modifierTail
  cases modifierChunkReply src ctx pos d start values with
  | fail reason => cases reason <;> simp [choiceReply]
  | hit => simp [choiceReply]

theorem modifierChunkReply_eq :
    modifierChunkReply src ctx pos d start values =
      match eval src (run grammar src d) ctx pos modifierChunk with
      | .fail reason => .fail reason
      | .hit xs next tr => .hit ⟨⟨start, next⟩, values ++ xs, false⟩ next tr := by
  rw [modifierChunkReply, modifierChunk, eval, eval, eval_ref]
  cases run grammar src d .modifier ctx pos with
  | fail => rfl
  | hit head next first =>
    simp only [modifierRest, eval_many, eval_nonStaticModifier]
    cases gather (fun q => nonStaticModifierReply src ctx q d) next (src.length - next + 1)
      <;> simp [prependReply]

theorem modifierChunk_static
    (hit : eval src (run grammar src d) ctx pos modifierChunk = .hit values stop tr) :
    values.any isStaticModifier = startsStatic src pos ctx.mode := by
  obtain ⟨⟨head, rest⟩, pair, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨_, _, _, first, tail, _⟩ := eval_seq_hit.mp pair
  rw [eval_ref] at first
  cases d with
  | zero => cases first
  | succ d =>
    have hz := (nonStatic_order (eval_many_hit.mp tail).2).1
    have none : rest.any isStaticModifier = false := by
      simpa [List.countP_eq_zero, List.any_eq_false] using hz
    change eval src (run grammar src d) ctx pos modifier = _ at first
    obtain ⟨t, _, hs, _⟩ := modifier_match first
    have static := modifier_static_iff hs first
    simp only [List.any_cons, none, Bool.or_false, startsStatic, hs]
    by_cases h : t.kind = .kwStatic
    · simp [isStaticModifier, h, static.mpr h]
    · have h' : head.kind ≠ .staticKeyword := fun hk => h (static.mp hk)
      simp [isStaticModifier, h, h']

theorem run_modifier_list (d : Nat) :
    run grammar src (d + 1) .modifier_list ctx pos = modifierListReply src ctx pos d := by
  change eval src (run grammar src d) ctx pos modifierList = _
  rw [modifierList, eval_tag, ite_eq_left (by rfl), eval, eval, eval_here]
  dsimp only
  rw [eval, eval, modifierListReply, modifierChunkReply_eq]
  cases h : eval src (run grammar src d) ctx pos modifierChunk with
  | fail => rfl
  | hit first next trace =>
    simp only [← modifierChunk_static h]
    cases first.any isStaticModifier with
    | true => simp [eval_here, Derivation.append]
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, modifierTail,
        modifierChunkReply_eq, List.nil_append]
      cases eval src (run grammar src d) ctx next modifierChunk with
      | fail reason => cases reason <;> simp [eval_here, choiceReply, prependReply, Derivation.append]
      | hit => simp [eval_here, choiceReply, prependReply, Derivation.append]

end Spec.TypeScript.Full
