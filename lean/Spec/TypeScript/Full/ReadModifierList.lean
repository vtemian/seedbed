import Spec.TypeScript.Full.ReadModifierRun
import Spec.TypeScript.Full.ModifierListRun

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {ctx : Context} {pos d start stop fuel : Nat} {r : Rule}
  {tr : Derivation} {value : Node} {values : List Node}

def startsStatic (src : Input) (pos : Nat) (mode : Mode) : Bool :=
  match Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes pos .normal with
  | .error _ => false
  | .ok t => t.kind == .kwStatic

def nonStaticModifierReply (src : Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .kwStatic then .fail .miss
    else Read.run grammar src d .modifier ctx pos

def modifierRest (src : Input) (ctx : Context) (pos d start : Nat) (values : List Node)
    (fuel : Nat) : Reply (Items Node) :=
  match gather (fun q => nonStaticModifierReply src ctx q d) pos fuel with
  | .fail reason => .fail reason
  | .hit xs next tr => .hit ⟨⟨start, next⟩, values ++ xs, false⟩ next tr

def modifierChunkReply (src : Input) (ctx : Context) (pos d start : Nat)
    (values : List Node) : Reply (Items Node) :=
  match Read.run grammar src d .modifier ctx pos with
  | .fail reason => .fail reason
  | .hit head next first =>
    prependReply first (modifierRest src ctx next d start (values ++ [head]) (src.length - next + 1))

def modifierTail (src : Input) (ctx : Context) (pos d start : Nat)
    (values : List Node) : Reply (Items Node) :=
  choiceReply (modifierChunkReply src ctx pos d start values)
    (.hit ⟨⟨start, pos⟩, values, false⟩ pos {})

def modifierListReply (src : Input) (ctx : Context) (pos d : Nat) : Reply (Items Node) :=
  markReply .modifier_list "keywords" pos
    (match modifierChunkReply src ctx pos d pos [] with
    | .fail reason => .fail reason
    | .hit items next tr =>
      if startsStatic src pos ctx.mode then .hit items next tr
      else prependReply tr (modifierTail src ctx next d pos items.values))

theorem eval_nonStaticModifier :
    Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos (nonStaticModifier (r := r)) =
      nonStaticModifierReply src ctx pos d := by
  rw [nonStaticModifier, Doc.eval, Doc.eval, Doc.eval, Doc.eval, nonStaticModifierReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases hk : t.kind = .kwStatic
    · simp [hk]
    · have h : (t.kind != .kwStatic) = true := by simp [hk]
      simp only [h, ↓reduceIte, Doc.eval_ref, ite_eq_right hk]
      cases Read.run grammar src d .modifier ctx pos <;> rfl

theorem nonStaticModifier_progress
    (hit : nonStaticModifierReply src ctx pos d = .hit value stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  unfold nonStaticModifierReply at hit
  split at hit
  · contradiction
  split at hit
  · contradiction
  exact modifier_progress hit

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
      dsimp only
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
      match Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos modifierChunk with
      | .fail reason => .fail reason
      | .hit xs next tr => .hit ⟨⟨start, next⟩, values ++ xs, false⟩ next tr := by
  rw [modifierChunkReply, modifierChunk, Doc.eval, Doc.eval, Doc.eval_ref]
  cases Read.run grammar src d .modifier ctx pos with
  | fail => rfl
  | hit head next first =>
    simp only [modifierRest, Doc.eval_many, eval_nonStaticModifier (src := src), Input.length]
    cases gather (fun q => nonStaticModifierReply src ctx q d) next (src.bytes.length - next + 1)
      <;> simp [prependReply]

private theorem nonStatic_false (hit : nonStaticModifierReply src ctx pos d = .hit value stop tr) :
    isStaticModifier value = false := by
  unfold nonStaticModifierReply at hit
  split at hit
  · contradiction
  next t hs =>
    split at hit
    · contradiction
    next ne =>
      obtain ⟨_, found, _, _, same⟩ := modifier_facts hit
      rw [hs] at found
      cases found
      simp [isStaticModifier, same, ne]

private theorem no_static
    (hit : gather (fun q => nonStaticModifierReply src ctx q d) pos fuel = .hit values stop tr) :
    values.any isStaticModifier = false := by
  induction fuel generalizing pos values stop tr with
  | zero => cases hit
  | succ fuel ih =>
    rw [gather] at hit
    cases first : nonStaticModifierReply src ctx pos d with
    | fail reason =>
      rw [first] at hit
      cases reason <;> cases hit
      rfl
    | hit x next marks =>
      have lt := (nonStaticModifier_progress first).1
      simp only [first, ite_eq_right (Nat.not_le_of_lt lt)] at hit
      cases rest : gather (fun q => nonStaticModifierReply src ctx q d) next fuel with
      | fail => rw [rest] at hit; contradiction
      | hit xs last tr' =>
        rw [rest] at hit
        cases hit
        simp only [List.any_cons, nonStatic_false first, Bool.false_or]
        exact ih rest

theorem modifierChunk_static
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos modifierChunk =
      .hit values stop tr) :
    values.any isStaticModifier = startsStatic src pos ctx.mode := by
  rw [modifierChunk, Doc.eval, Doc.eval, Doc.eval_ref] at hit
  cases first : Read.run grammar src d .modifier ctx pos with
  | fail => rw [first] at hit; contradiction
  | hit head next trace =>
    simp only [first, Doc.eval_many, eval_nonStaticModifier (src := src)] at hit
    cases rest : gather (fun q => nonStaticModifierReply src ctx q d) next
        (src.bytes.length - next + 1) with
    | fail => rw [rest] at hit; contradiction
    | hit xs last tail =>
      rw [rest] at hit
      cases hit
      obtain ⟨t, found, _, _, same⟩ := modifier_facts first
      simp only [List.any_cons, no_static rest, Bool.or_false, startsStatic, found]
      apply Bool.eq_iff_iff.mpr
      simpa [isStaticModifier] using same

theorem modifierRest_none (bytes : Source) (ctx : Context) (p depth start : Nat)
    (values : List Node) (fuel : Nat) :
    modifierRest ⟨bytes, none, .typescript⟩ ctx p depth start values fuel =
      Full.modifierRest bytes ctx p depth start values fuel := by
  simp only [modifierRest, Full.modifierRest, nonStaticModifierReply, Full.nonStaticModifierReply,
    Doc.scan_plain, run_none]
  rfl

theorem run_modifier_list (d : Nat) :
    Read.run grammar src (d + 1) .modifier_list ctx pos = modifierListReply src ctx pos d := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos modifierList = _
  rw [modifierList, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, Doc.eval_here]
  dsimp only
  rw [Doc.eval, Doc.eval, modifierListReply, modifierChunkReply_eq]
  cases h : Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos modifierChunk with
  | fail => rfl
  | hit first next trace =>
    simp only [← modifierChunk_static h]
    cases first.any isStaticModifier with
    | true => simp [Doc.eval_here, Derivation.append]
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, modifierTail,
        modifierChunkReply_eq, List.nil_append]
      cases Doc.eval src.entry src.bytes (Read.run grammar src d) ctx next modifierChunk with
      | fail reason => cases reason <;> simp [Doc.eval_here, choiceReply, prependReply, Derivation.append]
      | hit => simp [Doc.eval_here, choiceReply, prependReply, Derivation.append]

end Spec.TypeScript.Full.Read
