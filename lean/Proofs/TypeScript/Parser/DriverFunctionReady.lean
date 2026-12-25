import Proofs.TypeScript.Parser.DriverFunctionOwner
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.function_signature

open Spec.TypeScript


structure Ready (src : reader.Input) (s t : full.Parser) (head : Head)
    (ctx scope : Initial.Context) (kind : Initial.FunctionKind) (pos : Usize)
    (first : Initial.Derivation) : Prop where
  mode : scope.mode = specMode t.mode
  context : head.key.q.context = full.project ctx
  signature : head.context = full.project scope
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src head.key.q.depth.val
  saved : head.key.saved = s.log.live
  ext : full.Extends s t
  gen : head.key.generator = kind.isGenerator
  isAsync : head.key.is_async = kind.isAsync
  lo : head.key.start.val ≤ pos.val
  tokens : trace.view t.log.entries = trace.view s.log.entries ++ first.observed

variable {src : reader.Input} {s t u : full.Parser} {head : Head} {ctx scope : Initial.Context}
  {kind : Initial.FunctionKind} {pos stop : Usize} {first tr : Initial.Derivation}

theorem Ready.push [src.Fresh] (h : Ready src s t head ctx scope kind pos first) (more : full.Extends t u)
    (advance : pos.val ≤ stop.val)
    (tokens : trace.view u.log.entries = trace.view t.log.entries ++ tr.observed) :
    Ready src s u head ctx scope kind stop (first.append tr) :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.signature, h.log, h.width,
    h.children, h.saved, h.ext.trans more, h.gen, h.isAsync, h.lo.trans advance,
    by simp [tokens, h.tokens]⟩

theorem Ready.move [src.Fresh] (h : Ready src s t head ctx scope kind pos first) (more : full.Extends t u)
    (same : u.log.entries = t.log.entries) : Ready src s u head ctx scope kind pos first :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.signature, h.log, h.width,
    h.children, h.saved, h.ext.trans more, h.gen, h.isAsync, h.lo, by rw [same, h.tokens]⟩

theorem Ready.emit [src.Fresh] (h : Ready src s t head ctx scope kind pos first)
    {node : full.Node} {value : Full.Node}
    (hd : full.decodeNode src.spec (full.decode src.spec t.nodes.val)
      node = some value)
    (span : value.span = specSpan node.span) (endEq : node.span.stop = pos) :
    publish t node ⦃ next out => delivers src s head.key.q
      (.hit value pos.val first) next out ⦄ := by
  apply WP.spec_mono (publish_spec h.ext.2.1 h.width hd span)
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
  · exact Delivers.done ⟨h.ext.trans grow, Or.inl size⟩
  rw [endEq] at rel
  exact Delivers.done ⟨h.ext.trans grow, _, _, _, rfl, ⟨item, rfl, rel⟩, by rw [same]; exact h.tokens⟩

end seedbed_typescript.parser.driver.function_signature
