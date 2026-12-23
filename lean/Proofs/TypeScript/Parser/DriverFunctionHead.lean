import Proofs.TypeScript.Parser.DriverFunctionParameters
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.function_signature

open Spec.TypeScript


def Key.innerContext (key : Key) (ctx : Initial.Context) : Initial.Context :=
  if key.owner.expression then ctx.enter .expression else ctx

def Key.exported (key : Key) (ctx : Initial.Context) : Bool :=
  key.owner.declaration && ctx.flags.declarationExport.isSome

def Key.scope (key : Key) (ctx : Initial.Context) : Initial.Context :=
  if key.exported ctx then (key.innerContext ctx).enter .exportBody else key.innerContext ctx

def Key.boundary (key : Key) (ctx : Initial.Context) (pos : Usize) : Usize :=
  if key.exported ctx then pos else key.anchor

private theorem bindResult {α β : Type} {m : Result α} {f : α → Result β} {out : Result β}
    (v : α) (h : m = ok v) (eq : f v = out) : Std.bind m f = out := by
  rw [h, Std.bind_ok, eq]

theorem make_head_eq (key : Key) (ctx : Initial.Context) (types : Option full.Items) (pos : Usize)
    (hc : key.q.context = full.project ctx) :
    make_head key types pos = ok ⟨key, types, full.project (key.scope ctx), key.boundary ctx pos⟩ := by
  unfold make_head
  apply bindResult (key.owner, key.owner.declaration)
  · cases key.owner <;> rfl
  dsimp only
  apply bindResult (key.q, key.exported ctx)
  · simp only [Key.exported, hc]
    cases key.owner.declaration <;> rfl
  apply bindResult key.owner.expression (expression_eq _)
  apply bindResult (full.project (key.innerContext ctx))
  · rw [hc, inner_eq]
    rfl
  apply bindResult (full.project (key.scope ctx))
  · unfold Key.scope
    cases key.exported ctx <;> rfl
  unfold Key.boundary
  cases key.exported ctx <;> rfl

theorem Key.inner_mode (key : Key) (ctx : Initial.Context) :
    (key.innerContext ctx).mode = ctx.mode := by
  unfold innerContext
  split <;> rfl

theorem Key.scope_mode (key : Key) (ctx : Initial.Context) :
    (key.scope ctx).mode = ctx.mode := by
  unfold scope
  split <;> exact key.inner_mode ctx

structure Before (src : Slice U8) (s t : full.Parser) (key : Key) (ctx : Initial.Context)
    (kind : Initial.FunctionKind) (build : Full.FunctionBuilder) (first : Initial.Derivation) :
    Prop where
  mode : ctx.mode = specMode t.mode
  context : key.q.context = full.project ctx
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src key.q.depth.val
  saved : key.saved = s.log.live
  ext : full.Extends s t
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens
  lo : key.start.val ≤ key.q.pos.val
  gen : key.generator = kind.isGenerator
  isAsync : key.is_async = kind.isAsync
  own : Owner.Valid (specSource src) t ctx key.start key.owner build

variable {src : Slice U8} {s t : full.Parser} {ctx : Initial.Context} {key : Key}
  {kind : Initial.FunctionKind} {build : Full.FunctionBuilder} {first : Initial.Derivation}

theorem Before.advance (h : Before src s t key ctx kind build first)
    {u : full.Parser} (more : full.Extends t u) {pos : Usize} (lo : key.q.pos.val ≤ pos.val)
    {tr : Initial.Derivation}
    (tokens : u.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens)
    {items : Option full.Items} {ts : Option Full.Delimited}
    (rel : full.resolveOptionalItems (specSource src) (full.decode (specSource src) u.nodes.val)
      items = some (ts.map Full.Delimited.items)) :
    (do let head ← make_head key items pos
        let k ← parameters src u.mode head pos
        ok (k, u)) ⦃ next out => delivers src s key.q
          (Initial.prependReply tr (Full.functionParams (specSource src) (key.scope ctx) pos.val
            key.q.depth.val (calls src key.q) kind (if key.exported ctx then pos.val else key.anchor.val)
            (build ts))) next out ⦄ := by
  let head : Head := ⟨key, items, full.project (key.scope ctx), key.boundary ctx pos⟩
  have ready : Ready src s u head ctx (key.scope ctx) kind pos tr :=
    ⟨(key.scope_mode ctx).trans (h.mode.trans (congrArg specMode more.1.symm)),
      h.context, rfl, h.log, h.width, h.children, h.saved, h.ext.trans more,
      h.gen, h.isAsync, h.lo.trans lo, tokens⟩
  have valid : head.Valid (specSource src) u ctx build ts := ⟨h.own.grow more.2.2.1, rel⟩
  rw [make_head_eq _ ctx _ _ h.context, Std.bind_ok]
  apply WP.spec_bind (parameters_spec ready valid)
  intro k done
  rw [WP.spec_ok]
  have eq : head.anchor.val = if key.exported ctx then pos.val else key.anchor.val := by
    simp only [head, Key.boundary]
    split <;> rfl
  rw [← eq]
  exact done

end seedbed_typescript.parser.driver.function_signature
