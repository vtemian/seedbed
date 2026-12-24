import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ClassBare
import Spec.TypeScript.Full.ClassElementRun

namespace Spec.TypeScript.Full

open Initial

theorem bareClassElement_span {n : Node} (h : bareClassElement n = true) (mods : Items Node) :
    (applyClassModifiers mods n).span = modifiedSpan mods n.span := by
  obtain ⟨_, k, fs, _⟩ := n
  cases k <;> try contradiction
  all_goals cases fs; rfl

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d stop : Nat} {extra : Rule → Bool}
  {v : Node} {tr : Derivation} {r : Rule}

def ClassResult (ctx : Context) (v : Node) : Prop :=
  bareClassElement v = true ∧ v.flags = Flags.ofContext ctx

private theorem fromChoice {a b : Body r Node}
    (hit : Doc.eval src.entry src.bytes call ctx pos (.choice a b) = .hit v stop tr) :
    Doc.eval src.entry src.bytes call ctx pos a = .hit v stop tr ∨ Doc.eval src.entry src.bytes call ctx pos b = .hit v stop tr := by
  rw [Doc.eval] at hit
  split at hit
  · exact Or.inr hit
  · exact Or.inl hit

private theorem noMods {ms : Option (Items Node)}
    (inside : ctx.flags.classMember.isSome = true)
    (hit : Doc.eval (owner := r) src.entry src.bytes call ctx pos memberModifiers = .hit ms stop tr) : ms = none := by
  rw [memberModifiers, Doc.eval_choice, Doc.eval_map, Doc.eval, Doc.eval] at hit
  simp only [inside, ↓reduceIte] at hit
  cases hit
  rfl

private theorem accessor_bare {label : Alternative r} {getter : Bool}
    (inside : ctx.flags.classMember.isSome = true)
    (hit : Doc.eval src.entry src.bytes call ctx pos (valueAccessor label getter) = .hit v stop tr) : ClassResult ctx v := by
  obtain ⟨_, _, parsed, _⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨mods, _, _, _, _, _, _, _⟩, body, rfl⟩ := Doc.eval_mapWithContext_hit.mp parsed
  obtain ⟨_, _, _, ms, _, _⟩ := Doc.eval_seq_hit.mp body
  rw [noMods inside ms]
  cases getter <;> exact ⟨rfl, rfl⟩

private theorem guard_value {α : Type} {a : Body r α} {v : α} {test : Context → α → Bool}
    (hit : Doc.eval src.entry src.bytes call ctx pos (.guard test a) = .hit v stop tr) :
    Doc.eval src.entry src.bytes call ctx pos a = .hit v stop tr := by
  rw [Doc.eval] at hit
  split at hit
  · contradiction
  next _ _ _ parsed =>
    split at hit
    · cases hit; exact parsed
    · contradiction

private theorem method_bare {label : Alternative .method_declaration} {kind : FunctionKind}
    (inside : ctx.flags.classMember.isSome = true)
    (hit : Doc.eval src.entry src.bytes call ctx pos (methodPart label kind) = .hit v stop tr) : ClassResult ctx v := by
  obtain ⟨_, _, parsed, _⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨_, mods, _, ⟨_, _, _⟩, _, _, _, _, _, _⟩, body, rfl⟩ := Doc.eval_mapWithContext_hit.mp parsed
  obtain ⟨_, _, _, _, tail, _⟩ := Doc.eval_seq_hit.mp body
  obtain ⟨_, _, _, ms, _, _⟩ := Doc.eval_seq_hit.mp tail
  rw [noMods inside (guard_value ms)]
  exact ⟨rfl, rfl⟩

theorem class_method_bare (inside : ctx.flags.classMember.isSome = true)
    (hit : Read.run (incremental extra) src d .method_declaration ctx pos = .hit v stop tr) :
    ClassResult ctx v := by
  have full := incremental_hit_full hit
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos methodDeclaration = _ at full
    rcases fromChoice full with h | rest
    · exact method_bare inside h
    rcases fromChoice rest with h | rest
    · exact method_bare inside h
    rcases fromChoice rest with h | h <;> exact method_bare inside h

theorem class_get_bare (inside : ctx.flags.classMember.isSome = true)
    (hit : Read.run (incremental extra) src d .get_accessor ctx pos = .hit v stop tr) :
    ClassResult ctx v := by
  have full := incremental_hit_full hit
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos getAccessor = _ at full
    exact accessor_bare inside full

theorem class_set_bare (inside : ctx.flags.classMember.isSome = true)
    (hit : Read.run (incremental extra) src d .set_accessor ctx pos = .hit v stop tr) :
    ClassResult ctx v := by
  have full := incremental_hit_full hit
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos setAccessor = _ at full
    exact accessor_bare inside full

theorem class_static_block_bare
    (hit : Read.run (incremental extra) src d .static_block ctx pos = .hit v stop tr) :
    ClassResult ctx v := by
  have full := incremental_hit_full hit
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos staticBlock = _ at full
    obtain ⟨_, _, parsed, _⟩ := Doc.eval_tag_hit.mp full
    obtain ⟨⟨_, _, _⟩, _, rfl⟩ := Doc.eval_mapWithContext_hit.mp parsed
    exact ⟨rfl, rfl⟩

theorem class_index_signature_bare
    (hit : Read.run (incremental extra) src d .index_signature ctx pos = .hit v stop tr) :
    ClassResult ctx v := by
  have full := incremental_hit_full hit
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos indexSignature = _ at full
    obtain ⟨_, _, parsed, _⟩ := Doc.eval_tag_hit.mp full
    obtain ⟨⟨_, _, _, _⟩, _, rfl⟩ := Doc.eval_mapWithContext_hit.mp parsed
    exact ⟨rfl, rfl⟩

theorem class_property_declaration_bare
    (hit : Read.run (incremental extra) src d .property_declaration ctx pos = .hit v stop tr) :
    ClassResult ctx v := by
  have full := incremental_hit_full hit
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos propertyDeclaration = _ at full
    obtain ⟨_, _, parsed, _⟩ := Doc.eval_tag_hit.mp full
    obtain ⟨⟨⟨_, ⟨_, _⟩, _, _, _⟩, _⟩, _, rfl⟩ := Doc.eval_mapWithContext_hit.mp parsed
    exact ⟨rfl, rfl⟩

theorem class_constructor_bare
    (hit : Read.run (incremental extra) src d .constructor_declaration ctx pos = .hit v stop tr) :
    ClassResult ctx v := by
  have full := incremental_hit_full hit
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos constructorDeclaration = _ at full
    rcases fromChoice full with h | h <;>
      obtain ⟨_, _, parsed, _⟩ := Doc.eval_tag_hit.mp h <;>
      obtain ⟨⟨_, _, _, _, _, _⟩, _, rfl⟩ := Doc.eval_mapWithContext_hit.mp parsed <;> exact ⟨rfl, rfl⟩

theorem class_auto_bare
    (hit : Read.run (incremental extra) src d .auto_accessor ctx pos = .hit v stop tr) :
    ClassResult ctx v := by
  have full := incremental_hit_full hit
  cases d with
  | zero => cases hit
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos autoAccessor = _ at full
    obtain ⟨_, child, _⟩ := autoAccessor_hit full
    cases d with
    | zero => cases child
    | succ d =>
      change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos propertyDeclaration = _ at child
      obtain ⟨_, _, parsed, _⟩ := Doc.eval_tag_hit.mp child
      obtain ⟨⟨⟨_, ⟨_, _⟩, _, _, _⟩, _⟩, _, rfl⟩ := Doc.eval_mapWithContext_hit.mp parsed
      exact ⟨rfl, rfl⟩

end Spec.TypeScript.Full
