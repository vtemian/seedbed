import Proofs.TypeScript.Check.FullLoopDeclarations
import Proofs.TypeScript.Check.FullLoopNames
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.loop_head

open Spec.TypeScript
open parser.full check_stack check_view source_file

structure Hits.Rel (r : Hits) (env : Full.CheckEnv) (v : Full.Visit) : Prop where
  multiple : r.declarations.multiple.map specSpan = Full.LoopCheck.multiple.run env v
  initialized : r.declarations.initialized.map specSpan = Full.LoopCheck.initialized.run env v
  annotated : r.declarations.annotated.map specSpan = Full.LoopCheck.annotated.run env v
  asyncName : r.async_name.map specSpan = Full.LoopCheck.asyncName.run env v
  context : r.waiting.context.map specSpan = Full.LoopCheck.context.run env v
  inStatic : r.waiting.in_static.map specSpan = Full.LoopCheck.inStatic.run env v
  destructured : r.destructured.map specSpan = Full.LoopCheck.destructured.run env v

private theorem initial_spec {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
    (all : Complete src x) (node : At src x h n) {info : Header} (hdr : HeaderRel info n) :
    initial x h info ⦃ r => ChildView src x r (Full.LoopCheck.initial n) ⦄ := by
  simp only [initial, reference.iteration_eq, hdr.tag, flow.ambient_eq hdr, Std.bind_ok,
    Full.LoopCheck.initial, Full.LoopCheck.enabled]
  cases n.kind.iterationBinding with
  | false => exact (WP.spec_ok _).mpr .none
  | true =>
    cases n.flags.ambient with
    | true => exact (WP.spec_ok _).mpr .none
    | false => exact roles.first_spec (key := 7#usize) (role := "initializer") all node rfl

theorem check_loop_head_using (src : Slice U8) {x : SourceFile} {h : Handle} {n : Full.Node}
    (all : Complete (specSource src) x) (node : At (specSource src) x h n)
    {s : Stack} {fs : List Full.CheckCursor.Frame}
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    (external : x.external.isSome = env.externalModule) :
    check_loop_head src x h s ⦃ r => r.Rel env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [check_loop_head]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  apply WP.spec_bind (initial_spec all node hdr)
  intro init hi
  apply WP.spec_bind (declarations_spec all n hi env bytes kind)
  intro decls hd
  apply WP.spec_bind (async_name_spec src all hdr hi)
  intro key hk
  apply WP.spec_bind (waiting_spec all node path hdr env external)
  intro wait hw
  apply WP.spec_bind (destructured_spec all hdr hi)
  intro pattern hp
  apply (WP.spec_ok _).mpr
  constructor
  · rw [Full.LoopCheck.multiple_run]; exact hd.multiple
  · rw [Full.LoopCheck.initialized_run]; exact hd.initialized
  · rw [Full.LoopCheck.annotated_run]; exact hd.annotated
  · rw [Full.LoopCheck.async_run, bytes]; exact hk
  · rw [Full.LoopCheck.context_run]; exact hw.context
  · rw [Full.LoopCheck.static_run]; exact hw.block
  · rw [Full.LoopCheck.destructured_run]; exact hp

end seedbed_typescript.check.loop_head
