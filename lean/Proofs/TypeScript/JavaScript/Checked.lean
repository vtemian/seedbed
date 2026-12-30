import Proofs.TypeScript.JavaScript.ModuleSyntax
import Spec.TypeScript.JavaScript.ModuleExamples
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.javascript.checked

open Spec.TypeScript

abbrev ReadOutput := core.result.Result source.SourceFile Error

def ReadPost (src : Slice U8) (kind : FileKind) (base : SourceType) (depth limit : Usize) :
    ReadOutput → Prop
  | .Err (.File why) => source.SourcePost src kind base depth (.Err why)
  | .Err .Capacity => ∃ f stop tr,
    JavaScript.parse (specSource src) kind.spec base.spec depth.val = .hit f stop tr ∧
      ∃ v ∈ (JavaScript.tree (specSource src) f).visits [], limit.val < v.path.length
  | .Err (.Violation issue) => ∃ i, issue.RelFor JavaScript.checkAlternatives i ∧
    JavaScript.ModuleSyntax.read (specSource src) kind.spec base.spec depth.val = .violation i
  | .Ok x => ∃ f tr,
    JavaScript.ModuleSyntax.read (specSource src) kind.spec base.spec depth.val =
      .hit f (specSource src).length tr ∧ x.Valid (specSource src) kind base f tr

theorem javascript_read_spec (src : Slice U8) (kind : FileKind) (base : SourceType)
    (depth limit : Usize) (h32 : U32.max < Usize.max) :
    read src kind base depth limit ⦃ r => ReadPost src kind base depth limit r ⦄ := by
  obtain ⟨raw, eq, post⟩ := parser.file.result_of_spec
    (source.javascript_parse_source_file_spec src kind base depth h32)
  rw [read, eq, Std.bind_ok]
  cases raw with
  | Err error => exact (WP.spec_ok _).mpr post
  | Ok x =>
    obtain ⟨f, tr, hit, valid⟩ := post
    apply WP.spec_bind (module_syntax.javascript_module_run_spec src x limit _ valid.tree)
    rintro (best | ⟨⟩) good
    · obtain ⟨win, _⟩ := good
      cases found : JavaScript.ModuleSyntax.check (JavaScript.tree (specSource src) f) with
      | none =>
        rw [found] at win
        cases win
        refine (WP.spec_ok _).mpr ⟨f, tr, ?_, valid⟩
        exact JavaScript.checked_hit.mpr ⟨hit, found⟩
      | some i =>
        rw [found] at win
        cases win with
        | some rel =>
          refine (WP.spec_ok _).mpr ⟨i, rel, ?_⟩
          exact JavaScript.checked_violation.mpr ⟨_, _, _, hit, found⟩
    · exact (WP.spec_ok _).mpr ⟨_, _, _, hit, good⟩

private theorem file_limit {src : Slice U8} {why : dispatch.StageError} {f stop tr}
    (hit : JavaScript.parse (specSource src) .js .module 128 = .hit f stop tr)
    (post : source.SourcePost src .Js .Module 128#usize (.Err why)) :
    why = .Parse .TooLarge := by
  cases why with
  | Pending => cases post
  | Parse reason =>
    cases reason
    case TooLarge => rfl
    case Miss => cases post
    all_goals
      rw [source.SourcePost] at post
      change JavaScript.parse (specSource src) .js .module 128 = .fail _ at post
      rw [hit] at post
      cases post

theorem javascript_import_type_spec (src : Slice U8)
    (bytes : specSource src = JavaScript.ModuleExamples.importSource) (h32 : U32.max < Usize.max) :
    read src .Js .Module 128#usize 3#usize ⦃ r =>
      (∃ i, r = .Err (.Violation i) ∧ specSpan i.span = ⟨0, 22⟩ ∧ i.priority.val = 352) ∨
      (r = .Err (.File (.Parse .TooLarge)) ∧
        source.SourcePost src .Js .Module 128#usize (.Err (.Parse .TooLarge))) ⦄ := by
  obtain ⟨f, stop, tr, i, hit, later, span, priority, fits⟩ := JavaScript.ModuleExamples.import_result
  rw [← bytes] at hit later fits
  apply WP.spec_mono (javascript_read_spec src .Js .Module 128#usize 3#usize h32)
  intro r post
  cases r with
  | Ok x =>
    obtain ⟨_, _, accepted, _⟩ := post
    change JavaScript.ModuleSyntax.read (specSource src) .js .module 128 = .hit _ _ _ at accepted
    rw [later] at accepted
    cases accepted
  | Err why =>
    cases why with
    | File error =>
      obtain rfl := file_limit hit post
      exact .inr ⟨rfl, post⟩
    | Capacity =>
      obtain ⟨_, _, _, parsed, v, member, large⟩ := post
      change JavaScript.parse (specSource src) .js .module 128 = .hit _ _ _ at parsed
      rw [hit] at parsed
      cases parsed
      exact False.elim (Nat.not_lt_of_le (fits v member) large)
    | Violation issue =>
      obtain ⟨j, rel, result⟩ := post
      change JavaScript.ModuleSyntax.read (specSource src) .js .module 128 = .violation j at result
      rw [later] at result
      cases result
      exact .inl ⟨issue, rfl, rel.span.trans span, rel.priority.trans priority⟩

end seedbed_typescript.parser.full.javascript.checked
