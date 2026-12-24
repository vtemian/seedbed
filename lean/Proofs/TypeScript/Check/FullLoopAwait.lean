import Spec.TypeScript.Full.CheckLoopAwait
import Proofs.TypeScript.Check.FullContainer
import Proofs.TypeScript.Check.FullFlowThrow
import Proofs.TypeScript.Parser.FullSignalValid
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.source_file

open Spec.TypeScript

theorem SourceFile.Valid.external_eq {src : Source} {kind : file.FileKind}
    {x : SourceFile} {f : Full.SourceFile src kind.spec} (valid : x.Valid src kind f) :
    x.external.isSome = f.env.externalModule :=
  file_module.optional_present valid.indicator

end seedbed_typescript.parser.full.source_file

namespace seedbed_typescript.check.loop_head

open Spec.TypeScript
open parser.full check_stack check_view source_file

theorem for_of_eq (tag : Tag) : for_of tag = ok (tag.view == .forOfStatement) := by
  cases tag <;> rfl

theorem await_eq {info : Header} {n : Full.Node} (hdr : HeaderRel info n) :
    info.flags.await_context = n.flags.awaitContext := congrArg Full.Flags.awaitContext hdr.flags

private theorem static_block_eq (t : Option Tag) :
    static_block t = ok (t.map Tag.view == some .classStaticBlockDeclaration) := by
  cases t with
  | none => rfl
  | some tag => cases tag <;> rfl

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
    {s : Stack} {fs : List Full.CheckCursor.Frame}

private theorem restricted_spec (all : Complete src x) (path : (projection src x).Path s fs)
    (env : Full.CheckEnv) (external : x.external.isSome = env.externalModule)
    (n : Full.Node) :
    restricted x s n.flags.awaitContext ⦃ r => r =
      Full.LoopCheck.restricted env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [restricted, Full.LoopCheck.restricted, ← external]
  cases n.flags.awaitContext with
  | true => exact (WP.spec_ok _).mpr rfl
  | false =>
    simp only [SourceFile.indicator, Std.bind_ok, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.true_and]
    cases x.external with
    | none =>
      simp only [core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceIte,
        Std.bind_ok]
      exact (WP.spec_ok _).mpr rfl
    | some =>
      apply WP.spec_bind (container.top_level_spec all path n)
      rintro _ rfl
      exact (WP.spec_ok _).mpr rfl

structure Waiting.Rel (r : Waiting) (env : Full.CheckEnv) (v : Full.Visit) : Prop where
  context : r.context.map specSpan = Full.LoopCheck.awaitResult env v false
  block : r.in_static.map specSpan = Full.LoopCheck.awaitResult env v true

theorem waiting_spec (all : Complete src x) (node : At src x h n)
    (path : (projection src x).Path s fs) {info : Header} (hdr : HeaderRel info n)
    (env : Full.CheckEnv) (external : x.external.isSome = env.externalModule) :
    waiting x h info s ⦃ r => r.Rel env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  let v : Full.Visit := ⟨n, Full.CheckCursor.path fs⟩
  have result (r : Waiting)
      (a : r.context.map specSpan = if Full.LoopCheck.ofLoop n then
        (n.atRole "awaitModifier").bind fun word =>
          if Full.LoopCheck.inside v.path == false && (false || Full.LoopCheck.restricted env v)
          then some word.span else none else none)
      (b : r.in_static.map specSpan = if Full.LoopCheck.ofLoop n then
        (n.atRole "awaitModifier").bind fun word =>
          if Full.LoopCheck.inside v.path == true && (true || Full.LoopCheck.restricted env v)
          then some word.span else none else none) :
      r.Rel env v := ⟨a, b⟩
  rw [waiting, for_of_eq, hdr.tag, flow.ambient_eq hdr, await_eq hdr, Std.bind_ok]
  cases on : n.kind == .forOfStatement with
  | false =>
    have disabled : Full.LoopCheck.ofLoop n = false := by simp [Full.LoopCheck.ofLoop, on]
    rw [disabled] at result
    exact (WP.spec_ok _).mpr (result _ rfl rfl)
  | true =>
    cases off : n.flags.ambient with
    | true =>
      have disabled : Full.LoopCheck.ofLoop n = false := by simp [Full.LoopCheck.ofLoop, off]
      rw [disabled] at result
      exact (WP.spec_ok _).mpr (result _ rfl rfl)
    | false =>
      have active : Full.LoopCheck.ofLoop n = true := by simp [Full.LoopCheck.ofLoop, on, off]
      rw [active] at result
      apply WP.spec_bind (roles.read_spec (key := 27#usize) (role := "awaitModifier")
        all node rfl)
      intro keyword found
      generalize n.atRole "awaitModifier" = value at found result
      cases found with
      | none => exact (WP.spec_ok _).mpr (result _ rfl rfl)
      | some good =>
        apply WP.spec_bind (flow.boundary_spec all path)
        intro scope eq
        rw [static_block_eq, eq, Std.bind_ok]
        rw [show (Full.AbruptCheck.boundary (Full.CheckCursor.path fs) ==
          some .classStaticBlockDeclaration) = Full.LoopCheck.inside v.path from rfl]
        cases inside : Full.LoopCheck.inside v.path with
        | true =>
          rw [inside] at result
          exact (WP.spec_ok _).mpr (result _ rfl (congrArg some good.span))
        | false =>
          rw [inside] at result
          apply WP.spec_bind (restricted_spec all path env external n)
          intro hit restrictedEq
          change hit = Full.LoopCheck.restricted env v at restrictedEq
          rw [← restrictedEq] at result
          cases hit with
          | true => exact (WP.spec_ok _).mpr (result _ (congrArg some good.span) rfl)
          | false => exact (WP.spec_ok _).mpr (result _ rfl rfl)

end seedbed_typescript.check.loop_head
