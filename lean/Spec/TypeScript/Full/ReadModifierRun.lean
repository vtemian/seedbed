import Spec.TypeScript.Full.ReadModifierFollow
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.ModifierRun

namespace Spec.TypeScript.Full.Read

open Initial

def modifierResult (x : Leaf .modifier) (src : Input) (ctx : Context) (pos : Nat)
    (t : Token) : Reply Node :=
  if modifierAhead src ctx t.span.stop t.kind then
    if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
      .fail (.syntaxError t.span.start)
    else x.hit ctx pos t
  else .fail .miss

def modifierWordReply (src : Input) (ctx : Context) (pos : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    match modifierSelect t.kind with
    | none => .fail .miss
    | some x => modifierResult x src ctx pos t

variable {src : Input} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token}

private theorem eval_modifierForm {x : Leaf .modifier} (ha : x.active ctx)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (modifierForm x) =
      if t.kind = x.token then modifierResult x src ctx pos t else .fail .miss := by
  rw [modifierForm, Doc.eval_tag, ite_eq_left ha.1, Doc.eval_mapWithContext, Doc.eval, Doc.eval, Doc.eval,
    tok, Doc.eval, hs]
  by_cases hk : t.kind = x.token
  · have he : t.kind ≠ .eof := fun h => ha.2 (hk.symm.trans h)
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
    rw [eval_modifierFollow (src := src), modifierResult, hk]
    cases modifierAhead src ctx t.span.stop x.token
    · rfl
    simp only [↓reduceIte]
    cases (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) <;> rfl
  · simp [hk, markReply]

private theorem modifierChoice_miss (answer : Reply Node) :
    choiceReply answer (.fail .miss) = answer := by
  cases answer with
  | hit => rfl
  | fail reason => cases reason <;> rfl

private theorem modifierChoices {xs : List (Leaf .modifier)}
    (ha : ∀ x ∈ xs, x.active ctx) (nd : ((xs ++ [staticModifier]).map Leaf.token).Nodup)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos (xs.foldr (fun x rest => .choice (modifierForm x) rest)
      (modifierForm staticModifier)) =
      match (xs ++ [staticModifier]).find? (fun x => t.kind == x.token) with
      | none => .fail .miss
      | some x => modifierResult x src ctx pos t := by
  induction xs with
  | nil =>
    rw [List.foldr_nil, eval_modifierForm (src := src) ⟨rfl, by decide⟩ hs]
    by_cases hk : t.kind = staticModifier.token <;> simp [hk]
  | cons x xs ih =>
    rw [List.cons_append, List.map_cons, List.nodup_cons] at nd
    have tail := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy)) nd.2
    rw [List.foldr_cons, Doc.eval_choice, eval_modifierForm (src := src) (ha x (by simp)) hs,
      tail, List.cons_append, List.find?_cons]
    by_cases hk : t.kind = x.token
    · have none : (xs ++ [staticModifier]).find? (fun y => t.kind == y.token) = Option.none := by
        apply List.find?_eq_none.mpr
        intro y hy he
        exact nd.1 (List.mem_map.mpr ⟨y, hy, (hk.symm.trans (eq_of_beq he)).symm⟩)
      rw [none, ite_eq_left hk, show (t.kind == x.token) = true by simp [hk]]
      exact modifierChoice_miss _
    · have hne : (t.kind == x.token) = false := by simp [hk]
      rw [ite_eq_right hk, hne]
      rfl

theorem run_modifier (d : Nat) :
    Read.run grammar src (d + 1) .modifier ctx pos = modifierWordReply src ctx pos := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos modifier = _
  unfold modifierWordReply
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error =>
    rw [modifier, modifierKeywords, List.foldr_cons, Doc.eval_choice, modifierForm, Doc.eval_tag,
      ite_eq_left (by rfl), Doc.eval_mapWithContext, Doc.eval, Doc.eval, Doc.eval, tok, Doc.eval, hs]
    rfl
  | ok t =>
    have active : modifierKeywords.all (fun x =>
        enabled .modifier x.label ctx && x.token != .eof) = true := by rfl
    refine modifierChoices (src := src) (call := Read.run grammar src d) (xs := modifierKeywords)
      ?_ modifierKeywords_distinct.1 hs
    intro x hx
    obtain ⟨ha, hn⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp active x hx)
    exact ⟨ha, by simpa using hn⟩

theorem modifier_facts {d stop : Nat} {n : Node} {tr : Derivation}
    (hit : Read.run grammar src d .modifier ctx pos = .hit n stop tr) :
    ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧
      stop = t.span.stop ∧ t.kind ≠ .eof ∧ (n.kind = .staticKeyword ↔ t.kind = .kwStatic) := by
  cases d with
  | zero => cases hit
  | succ d =>
    rw [run_modifier, modifierWordReply] at hit
    split at hit
    · contradiction
    next t hs =>
      split at hit
      · contradiction
      next x hx =>
        unfold modifierResult at hit
        split at hit
        · split at hit
          · contradiction
          · unfold Leaf.hit at hit
            cases hit
            obtain ⟨mem, kind⟩ := modifierSelect_some.mp hx
            have facts : ∀ a ∈ modifierKeywords ++ [staticModifier], a.token ≠ .eof ∧
                (a.kind = .staticKeyword ↔ a.token = .kwStatic) := by decide +kernel
            refine ⟨t, hs, rfl, ?_⟩
            rw [kind]
            exact facts x mem
        · contradiction

theorem modifier_progress {d stop : Nat} {n : Node} {tr : Derivation}
    (hit : Read.run grammar src d .modifier ctx pos = .hit n stop tr) :
    pos < stop ∧ stop ≤ src.length := by
  obtain ⟨t, hs, rfl, ne, _⟩ := modifier_facts hit
  exact scan_progress (src := src) (mode := ctx.mode) (pos := pos) (goal := .normal)
    (t := t) hs ne

end Spec.TypeScript.Full.Read
