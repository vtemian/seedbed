import Spec.TypeScript.Full.AssignmentOperator
import Spec.TypeScript.Full.ModifierEval
import Spec.TypeScript.Full.ModifierFollow

namespace Spec.TypeScript.Full

open Initial

def modifierSelect (k : TokenKind) : Option (Leaf .modifier) :=
  (modifierKeywords ++ [staticModifier]).find? (fun x => k == x.token)

theorem modifierSelect_some {k : TokenKind} {x : Leaf .modifier} :
    modifierSelect k = some x ↔ x ∈ modifierKeywords ++ [staticModifier] ∧ k = x.token :=
  findToken_some modifierKeywords_distinct.1

private def modifierFields : (layout : List Slot) → Option (Fields Node layout)
  | [] => some .nil
  | _ :: _ => none

def modifierNode (k : TokenKind) (span : Span) (flags : Flags) : Option Node :=
  (modifierSelect k).bind fun x =>
    (modifierFields x.kind.layout).map fun fs => .mk span x.kind fs flags

theorem modifierNode_span {k : TokenKind} {span : Span} {flags : Flags} {n : Node}
    (h : modifierNode k span flags = some n) : n.span = span := by
  unfold modifierNode at h
  obtain ⟨_, _, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hm
  rfl

theorem modifierSelect_node {k : TokenKind} {x : Leaf .modifier}
    (hs : modifierSelect k = some x) (t : Token) (flags : Flags) :
    modifierNode k t.span flags = some (.mk t.span x.kind (x.fields t) flags) := by
  rw [modifierNode, hs]
  have hm := (modifierSelect_some.mp hs).1
  simp only [modifierKeywords, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

def Leaf.modifierResult (x : Leaf .modifier) (src : Source) (ctx : Context) (pos : Nat)
    (t : Token) : Reply Node :=
  if modifierAhead src ctx t.span.stop t.kind then
    if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
      .fail (.syntaxError t.span.start)
    else x.hit ctx pos t
  else .fail .miss

def modifierWordReply (src : Source) (ctx : Context) (pos : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok t =>
    match modifierSelect t.kind with
    | none => .fail .miss
    | some x => x.modifierResult src ctx pos t

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {t : Token}

private theorem eval_modifierForm {x : Leaf .modifier} (ha : x.active ctx)
    (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (modifierForm x) =
      if t.kind = x.token then x.modifierResult src ctx pos t else .fail .miss := by
  rw [modifierForm, eval_tag, ite_eq_left ha.1, eval_mapWithContext, eval, eval, eval,
    tok, eval, hs]
  by_cases hk : t.kind = x.token
  · have he : t.kind ≠ .eof := fun h => ha.2 (hk.symm.trans h)
    simp only [ite_eq_left (And.intro hk he), ite_eq_left hk]
    rw [eval_modifierFollow, Leaf.modifierResult, hk]
    cases modifierAhead src ctx t.span.stop x.token
    · rfl
    cases (!ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced)) <;> rfl
  · simp [hk, markReply]

private theorem modifierChoice_miss (answer : Reply Node) :
    choiceReply answer (.fail .miss) = answer := by
  cases answer with
  | hit => rfl
  | fail reason => cases reason <;> rfl

private theorem modifierChoices {xs : List (Leaf .modifier)}
    (ha : ∀ x ∈ xs, x.active ctx) (nd : ((xs ++ [staticModifier]).map Leaf.token).Nodup)
    (hs : scan src pos .normal ctx.mode = .ok t) :
    eval src call ctx pos (xs.foldr (fun x rest => .choice (modifierForm x) rest)
      (modifierForm staticModifier)) =
      match (xs ++ [staticModifier]).find? (fun x => t.kind == x.token) with
      | none => .fail .miss
      | some x => x.modifierResult src ctx pos t := by
  induction xs with
  | nil =>
    rw [List.foldr_nil, eval_modifierForm ⟨rfl, by decide⟩ hs]
    by_cases hk : t.kind = staticModifier.token <;> simp [hk]
  | cons x xs ih =>
    rw [List.cons_append, List.map_cons, List.nodup_cons] at nd
    have tail := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy)) nd.2
    rw [List.foldr_cons, eval_choice, eval_modifierForm (ha x (by simp)) hs,
      tail, List.cons_append, List.find?_cons]
    by_cases hk : t.kind = x.token
    · have none : (xs ++ [staticModifier]).find? (fun y => t.kind == y.token) = Option.none := by
        apply List.find?_eq_none.mpr
        intro y hy he
        exact nd.1 (List.mem_map.mpr ⟨y, hy, (hk.symm.trans (eq_of_beq he)).symm⟩)
      rw [none, ite_eq_left hk, ite_eq_left (show (t.kind == x.token) = true by simp [hk])]
      exact modifierChoice_miss _
    · have hne : (t.kind == x.token) = false := by simp [hk]
      rw [ite_eq_right hk, hne]
      rfl

theorem run_modifier (d : Nat) :
    run grammar src (d + 1) .modifier ctx pos = modifierWordReply src ctx pos := by
  change eval src (run grammar src d) ctx pos modifier = _
  unfold modifierWordReply
  cases hs : scan src pos .normal ctx.mode with
  | error =>
    rw [modifier, modifierKeywords, List.foldr_cons, eval_choice, modifierForm, eval_tag,
      ite_eq_left (by rfl), eval_mapWithContext, eval, eval, eval, tok, eval, hs]
    rfl
  | ok t =>
    have active : modifierKeywords.all (fun x =>
        enabled .modifier x.label ctx && x.token != .eof) = true := by rfl
    refine modifierChoices (call := run grammar src d) (xs := modifierKeywords)
      ?_ modifierKeywords_distinct.1 hs
    intro x hx
    obtain ⟨ha, hn⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp active x hx)
    exact ⟨ha, by simpa using hn⟩

end Spec.TypeScript.Full
