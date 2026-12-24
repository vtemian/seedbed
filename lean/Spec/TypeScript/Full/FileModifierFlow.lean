import Spec.TypeScript.Full.FileFields
import Spec.TypeScript.Full.ModifierListKinds
import Spec.TypeScript.Full.DeclarationBare
import Spec.TypeScript.Full.ClassBare
import Spec.TypeScript.Full.TypeMemberRun

namespace Spec.TypeScript.Full

open Initial

namespace FileSignal

def withModifiers (mods : Flow (Option Node)) (r : Row (Option Node)) : Row (Option Node) :=
  { r with tree := ⟨mods.meta <|> r.tree.meta, (r.accepts && mods.possible) || r.tree.possible,
      mods.ts.merge r.tree.ts, mods.tsx.merge r.tree.tsx⟩ }

def withDeclaration (r : Row (Option Node)) (decl exported : Bool) : Row (Option Node) :=
  let ambient := decide (r.tag = .ambient)
  { r with
    accepts := if ambient && decl then false else r.accepts
    tree := if ambient && decl then { r.tree with possible := false } else r.tree
    explicit := if ambient || decide (r.tag = .exportable)
      then r.explicit || exported else r.explicit }

private theorem ambient_child (src : Source) (n : Node) (safe : n.kind ≠ .metaProperty) :
    (inspect src (ambientModifier n)).child = (inspect src n).child := by
  obtain ⟨span, k, fs, flags⟩ := n
  unfold ambientModifier
  erw [inspect_mk, inspect_mk]
  cases k <;> first | rfl | contradiction

theorem many_ambient (src : Source) (xs : List Node) (safe : modifierKinds xs = true) :
    many src (xs.map ambientModifier) = many src xs := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    obtain ⟨ok, rest⟩ := Bool.and_eq_true_iff.mp safe
    have clean : n.kind ≠ .metaProperty := by simpa using! ok
    rw [List.map_cons, many_cons, many_cons, ambient_child src n clean, ih rest]

theorem many_styled (src : Source) (ms : Items Node) (safe : modifierKinds ms.values = true)
    (amb : Bool) : many src (styledModifiers ms amb).values = many src ms.values := by
  cases amb
  · rfl
  · exact many_ambient _ _ safe

theorem many_named (src : Source) (ms : Items Node) (safe : modifierKinds ms.values = true) :
    many src (classNamedModifiers ms).values = many src ms.values := by
  unfold classNamedModifiers
  split
  · exact many_ambient _ _ safe
  · rfl

theorem any_styled (ms : Items Node) (amb : Bool) (k : Kind) :
    (styledModifiers ms amb).values.any (fun n => n.kind == k) =
      ms.values.any (fun n => n.kind == k) := by
  cases amb
  · rfl
  · unfold styledModifiers
    simp only [↓reduceIte, List.any_map]
    congr 1
    funext n
    cases n
    rfl

theorem importEquals_explicit (span : Span) (mods : Items Node)
    (fs : Fields Node [.child "name", .flag "isTypeOnly", .child "moduleReference"])
    (flags : Flags) :
    (Node.mk span .importEqualsDeclaration (.optionalMany (some mods) fs) flags).explicitModule =
      (hasExportModifier (some mods) ||
        (Node.mk span .importEqualsDeclaration (.optionalMany none fs) flags).explicitModule) := by
  cases fs with
  | child key rest =>
    cases rest with
    | flag typed tail =>
      cases tail with
      | child v rem => cases rem; rfl

theorem distribute_accepts (accepts modifiers children : Bool) :
    (accepts && (modifiers || children)) =
      ((accepts && modifiers) || (accepts && children)) := by
  cases accepts <;> rfl

end FileSignal

end Spec.TypeScript.Full
