import Proofs.TypeScript.Parser.FullSignalFamily
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

theorem neutral_functionStar (src : Source) (k : Full.Kind) (key : String)
    (ctx : Context) (s : Option text.Span) :
    fields src k ((functionStar ctx s).toList.map (Prod.mk key)) = .empty := by
  cases s
  · rfl
  · rw [fields_optional]
    simp only [functionStar, Option.map_some, Option.getD_some]
    erw [inspect_mk]
    cases usage k key <;> rfl

theorem neutral_objectQuestion (src : Source) (k : Full.Kind) (key : String)
    (ctx : Context) (s : Option text.Span) :
    fields src k ((objectQuestion ctx s).toList.map (Prod.mk key)) = .empty := by
  cases s
  · rfl
  · rw [fields_optional]
    simp only [objectQuestion, Option.map_some, Option.getD_some]
    erw [inspect_mk]
    cases usage k key <;> rfl

theorem neutral_objectBang (src : Source) (k : Full.Kind) (key : String)
    (ctx : Context) (s : Option text.Span) :
    fields src k ((objectBang ctx s).toList.map (Prod.mk key)) = .empty := by
  cases s
  · rfl
  · rw [fields_optional]
    simp only [objectBang, Option.map_some, Option.getD_some]
    erw [inspect_mk]
    cases usage k key <;> rfl

theorem neutral_objectEqual (src : Source) (k : Full.Kind) (key : String)
    (ctx : Context) (s : Option text.Span) :
    fields src k ((objectEqual ctx s).toList.map (Prod.mk key)) = .empty := by
  cases s
  · rfl
  · rw [fields_optional]
    simp only [objectEqual, Option.map_some, Option.getD_some]
    erw [inspect_mk]
    cases usage k key <;> rfl

theorem neutral_loopAwait (src : Source) (k : Full.Kind) (key : String)
    (ctx : Full.Flags) (s : Option text.Span) :
    fields src k ((loopAwait ctx s).toList.map (Prod.mk key)) = .empty := by
  cases s
  · rfl
  · rw [fields_optional]
    simp only [loopAwait, Option.map_some, Option.getD_some]
    erw [inspect_mk]
    cases usage k key <;> rfl

theorem neutral_functionModifiers (src : Source) (ctx : Context) (p : Usize)
    (s : Option text.Span) : optMany src (functionModifiers ctx p s) = .empty := by
  cases s with
  | none => rfl
  | some s =>
    change many src [_] = .empty
    erw [many_cons, inspect_mk]
    rfl

theorem neutral_star_modifier (src : Source) (v : Option Full.Node) (pos : Nat) :
    optMany src (v.map (Full.arrowSingleton pos)) =
      optFlow v (fun n => (Full.FileSignal.inspect src n).child) :=
  single_modifier src pos v

end seedbed_typescript.parser.full.file_module
