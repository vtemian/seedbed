import Spec.TypeScript.Full.ExpressionEval
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}
  {r : Rule} {value aliasLabel typed typeAlias : Alternative r} {part : Specifier}

private theorem specifierChoice_hit {a b : Body r Specifier}
    (hit : eval src call ctx pos (.choice a b) = .hit part stop tr) :
    eval src call ctx pos a = .hit part stop tr ∨ eval src call ctx pos b = .hit part stop tr := by
  rw [eval] at hit
  split at hit
  · exact .inr hit
  · exact .inl hit

theorem specifierParts_mark
    (hit : eval src call ctx pos (specifierParts value aliasLabel typed typeAlias) = .hit part stop tr) :
    let label := if part.isTypeOnly then (if part.property.isSome then typeAlias else typed)
                 else (if part.property.isSome then aliasLabel else value)
    tr.marks.head? = some ⟨r, label.val, pos, stop⟩ := by
  dsimp only [specifierParts] at hit
  rcases specifierChoice_hit hit with ha | rest
  · obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp ha
    obtain ⟨⟨_, _, _, _⟩, _, rfl⟩ := eval_map_hit.mp hm
    rfl
  rcases specifierChoice_hit rest with ha | names
  · obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp ha
    obtain ⟨⟨_, _, _, _⟩, _, rfl⟩ := eval_map_hit.mp hm
    rfl
  rcases specifierChoice_hit names with ht | hv
  · obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp ht
    obtain ⟨⟨_, _, _⟩, _, rfl⟩ := eval_map_hit.mp hm
    rfl
  · obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hv
    obtain ⟨⟨_, _⟩, _, rfl⟩ := eval_map_hit.mp hm
    rfl

theorem specifier_hit {isImport : Bool} {node : Node}
    (hit : eval src call ctx pos (specifier isImport value aliasLabel typed typeAlias) = .hit node stop tr) :
    ∃ part, eval src call ctx pos (specifierParts value aliasLabel typed typeAlias) = .hit part stop tr ∧
      (isImport = true → part.token.kind = .privateIdentifier ∨ NameRole.ordinary.accepts part.token.kind = true ∧
        ctx.permitsReference part.token.kind = true) ∧
      node.span = ⟨part.start, part.name.span.stop⟩ ∧
      node.children = part.property.toList ++ [part.name] ∧
      node = (if isImport then Node.inContext ctx node.span .importSpecifier
          (.flag part.isTypeOnly (.optional part.property (.child part.name .nil)))
        else Node.inContext ctx node.span .exportSpecifier
          (.flag part.isTypeOnly (.optional part.property (.child part.name .nil)))) := by
  obtain ⟨p, hp, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨parts, allowed⟩ := eval_validate_hit.mp hp
  refine ⟨p, parts, ?_, ?_⟩
  · intro h
    subst isImport
    cases ok : typeParameterName ctx p.token with
    | false => exact .inl (by simpa [Specifier.issue, ok] using allowed)
    | true => exact .inr (by simpa only [typeParameterName, Bool.and_eq_true] using ok)
  · cases isImport <;> exact ⟨rfl, rfl, rfl⟩

end Spec.TypeScript.Full
