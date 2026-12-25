import Proofs.TypeScript.Parser.DriverFunctionTypes
import Proofs.TypeScript.Parser.DriverImportToken
import Proofs.TypeScript.Parser.FullNames
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.functions

open Spec.TypeScript


open function_signature

def Lead.isAsync (l : Lead) : Bool :=
  if l.expression then l.modifier.isSome else l.q.context.async_modifier

def Lead.inner (l : Lead) (ctx : Initial.Context) : Initial.Context :=
  if l.expression then ctx.enter .expression else ctx

def Name.value (n : Name) (ctx : Initial.Context) : Full.FunctionLead :=
  let c := full.project (n.lead.inner ctx)
  ⟨n.lead.start.val, full.functionModifiers c n.lead.q.pos n.lead.modifier,
    full.functionStar c n.star, Full.functionKind n.lead.isAsync n.star.isSome, n.lead.expression⟩

def Name.key (n : Name) (id : Option full.NodeId) (pos : Usize) : Key :=
  let l := n.lead
  let owner := if l.expression then Owner.Expression l.q.pos l.modifier n.star id
    else Owner.Declaration n.star id
  ⟨{ l.q with pos }, l.saved, l.start, n.anchor, l.isAsync, n.star.isSome, owner⟩

theorem is_async_eq (l : Lead) : is_async l = ok l.isAsync := by
  cases h : l.expression <;> cases m : l.modifier <;>
    simp only [is_async, Lead.isAsync, h, m, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem signature_eq (n : Name) (id : Option full.NodeId) (pos : Usize) :
    signature n id pos = types (n.key id pos) := by
  cases he : n.lead.expression <;>
    simp only [signature, Name.key, he, is_async_eq, Lead.isAsync, Std.bind_ok,
      Bool.false_eq_true, ↓reduceIte] <;>
    cases n.star <;> rfl

theorem Name.owner_valid {src : Source} {t : full.Parser} {n : Name} {id : Option full.NodeId}
    {v : Option Full.Node} (ctx : Initial.Context) (pos : Usize)
    (hn : full.resolveOptional (full.decode src t.nodes.val) id = some v) :
    Owner.Valid src t ctx n.lead.start (n.key id pos).owner ((n.value ctx).build ctx v) := by
  cases h : n.lead.expression <;>
    simp only [Name.key, Name.value, Lead.inner, h, Bool.false_eq_true, ↓reduceIte]
  · exact .declaration hn
  · exact .expression hn

structure Ready (src : reader.Input) (s t : full.Parser) (l : Lead) (ctx : Initial.Context)
    (pos : Usize) (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : l.q.context = full.project ctx
  log : s.log.Valid
  width : U32.max < Usize.max
  children : Children src l.q.depth.val
  saved : l.saved = s.log.live
  ext : full.Extends s t
  lo : l.start.val ≤ pos.val
  tokens : trace.view t.log.entries = trace.view s.log.entries ++ first.observed
  unmarked : first.marks = []

variable {src : reader.Input} {s t : full.Parser} {ctx : Initial.Context}
  {n : Name} {first : Initial.Derivation}

theorem signature_spec [src.Fresh] (h : Ready src s t n.lead ctx n.anchor first)
    {id : Option full.NodeId} {v : Option Full.Node} {u : full.Parser}
    {pos : Usize} {tr : Initial.Derivation} (more : full.Extends t u)
    (ht : trace.view u.log.entries = trace.view s.log.entries ++ tr.observed)
    (lo : n.anchor.val ≤ pos.val)
    (hn : full.resolveOptional (full.decode src.spec u.nodes.val) id = some v) :
    signature n id pos ⦃ next => delivers src s n.lead.q
      (Initial.prependReply tr (Full.functionTypes src.spec ((n.value ctx).inner ctx)
        pos.val n.lead.q.depth.val (calls src n.lead.q) (n.value ctx).kind
        n.anchor.val ((n.value ctx).exported ctx) ((n.value ctx).build ctx v))) next u ⦄ := by
  let key := n.key id pos
  have scope : key.innerContext ctx = (n.value ctx).inner ctx := by
    cases he : n.lead.expression <;>
      simp [key, Key.innerContext, Name.key, Name.value, Full.FunctionLead.inner, he, Owner.expression]
  have exported : key.exported ctx = (n.value ctx).exported ctx := by
    cases he : n.lead.expression <;>
      simp [key, Key.exported, Name.key, Name.value, Full.FunctionLead.exported, he, Owner.declaration]
  rw [signature_eq, ← scope, ← exported]
  exact types_spec src s u key ctx (n.value ctx).kind ((n.value ctx).build ctx v) tr
    (h.mode.trans (congrArg specMode more.1.symm)) h.context h.log h.width h.children h.saved
    (h.ext.trans more) ht (h.lo.trans lo) (Full.functionKind_generator _ _).symm
    (Full.functionKind_async _ _).symm (Name.owner_valid (n := n) ctx pos hn)

end seedbed_typescript.parser.driver.functions
