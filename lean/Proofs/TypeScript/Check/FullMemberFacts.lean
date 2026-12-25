import Proofs.TypeScript.Check.FullModifiers
import Spec.TypeScript.Full.CheckClassPair
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.modifiers

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

structure Seen.Facts (s : Seen) (n : Full.Node) : Prop where
  hidden : s.private = n.hasModifier .privateKeyword
  guarded : s.protected = n.hasModifier .protectedKeyword
  exported : s.export = n.hasModifier .exportKeyword
  «abstract» : s.is_abstract = n.hasModifier .abstractKeyword
  declared : s.declare = n.hasModifier .declareKeyword
  fixed : core.option.Option.is_some s.in_static = n.hasModifier .staticKeyword

theorem facts_spec (all : Complete src x) (node : At src x h n) :
    collect x h ⦃ r => r.Facts n ⦄ := by
  apply WP.spec_mono (collect_spec all node)
  intro s eq
  have flag {p : Full.Modifiers.Seen → Bool} (k : Full.Kind)
      (same : p (Full.Modifiers.collect (n.childrenAt "modifiers").reverse) =
        Full.Modifiers.has (n.childrenAt "modifiers").reverse k) :
      p s.view = n.hasModifier k := by
    rw [eq, same]
    exact has_reverse _ _
  refine ⟨flag (p := Full.Modifiers.Seen.isPrivate) .privateKeyword rfl,
    flag (p := Full.Modifiers.Seen.isProtected) .protectedKeyword rfl,
    flag (p := Full.Modifiers.Seen.exported) .exportKeyword rfl,
    flag (p := Full.Modifiers.Seen.isAbstract) .abstractKeyword rfl,
    flag (p := Full.Modifiers.Seen.declared) .declareKeyword rfl, ?_⟩
  change s.in_static.isSome = _
  have spot := congrArg Full.Modifiers.Seen.inStatic eq
  change s.in_static.map specSpan = _ at spot
  rw [← Option.isSome_map (f := specSpan), spot]
  exact (Full.Modifiers.has_spot _ _).symm.trans (has_reverse _ _)

end seedbed_typescript.check.modifiers

namespace seedbed_typescript.check.class_member_check

open Spec.TypeScript

theorem level_spec {s : modifiers.Seen} {n : Full.Node} (h : s.Facts n) :
    level s ⦃ r => r.val = n.accessLevel ⦄ := by
  rw [level, Full.Node.accessLevel, h.hidden, h.guarded]
  cases n.hasModifier .privateKeyword <;> cases n.hasModifier .protectedKeyword <;>
    exact (WP.spec_ok _).mpr rfl

end seedbed_typescript.check.class_member_check
