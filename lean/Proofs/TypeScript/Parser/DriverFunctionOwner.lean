import Proofs.TypeScript.Parser.DriverSignatureFinish
import Proofs.TypeScript.Parser.FullCheckedStop
import Spec.TypeScript.Full.ClassConstructorRun
import Spec.TypeScript.Full.FunctionRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.function_signature

open Spec.TypeScript


abbrev calls (src : reader.Input) (q : full.Request) := signature.calls src q.depth

abbrev delivers (src : reader.Input) (s : full.Parser) (q : full.Request) (a : Initial.Reply Full.Node) :=
  Delivers src (q.depth.val + 1) (nodePost src s a)

def Owner.expression : Owner → Bool
  | .Expression .. => true
  | _ => false

def Owner.declaration : Owner → Bool
  | .Declaration .. => true
  | _ => false

theorem expression_eq (owner : Owner) : expression owner = ok owner.expression := by
  cases owner <;> rfl

theorem inner_eq (ctx : Initial.Context) (e : Bool) :
    inner (full.project ctx) e = ok (full.project (if e then ctx.enter .expression else ctx)) := by
  cases e <;> rfl

def expressionTarget : Full.FunctionTarget → Bool
  | .expression _ => true
  | .declaration _ => false

def declared (ctx : Initial.Context) (start : Usize) (star : Option text.Span)
    (n : Option Full.Node) : Full.FunctionBuilder :=
  Full.FunctionLead.build
    ⟨start.val, none, full.functionStar (full.project ctx) star, .ordinary, false⟩ ctx n

def expressed (ctx : Initial.Context) (pos start : Usize) (modifier star : Option text.Span)
    (n : Option Full.Node) : Full.FunctionBuilder :=
  let c := full.project (ctx.enter .expression)
  Full.FunctionLead.build ⟨start.val, full.functionModifiers c pos modifier,
      full.functionStar c star, .ordinary, true⟩ ctx n

inductive Owner.Valid (src : Source) (t : full.Parser) (ctx : Initial.Context) (start : Usize) :
    Owner → Full.FunctionBuilder → Prop where
  | declaration {star : Option text.Span} {id : Option full.NodeId} {n : Option Full.Node}
      (hn : full.resolveOptional (full.decode src t.nodes.val) id = some n) :
      Valid src t ctx start (.Declaration star id) (declared ctx start star n)
  | expression {pos : Usize} {modifier star : Option text.Span} {id : Option full.NodeId}
      {n : Option Full.Node} (hn : full.resolveOptional (full.decode src t.nodes.val) id = some n) :
      Valid src t ctx start (.Expression pos modifier star id)
        (expressed ctx pos start modifier star n)
  | classConstructor : Valid src t ctx start .Constructor
      (fun ts ps ty => .declaration (Full.Node.classConstructor ctx start.val ts ps ty))
  | accessor {getter : Bool} {ms : Option full.Items} {mods : Option (Initial.Items Full.Node)}
      {kw : Token} {id : full.NodeId} {key : Full.Node}
      (hm : full.resolveOptionalItems src (full.decode src t.nodes.val) ms = some mods)
      (hk : full.Means src t id key)
      (hs : ((mods.bind (·.values.head?)).map (·.span.start)).getD kw.span.start = start.val) :
      Valid src t ctx start (.Accessor getter ms id)
        (fun ts ps ty => .declaration (Full.Node.valueAccessor ctx getter mods kw key ts ps ty))
  | method {ms : Option full.Items} {mods : Option (Initial.Items Full.Node)}
      {star : Option text.Span} {id : full.NodeId} {key : Full.Node}
      {question bang : Option text.Span}
      (hm : full.resolveOptionalItems src (full.decode src t.nodes.val) ms = some mods)
      (hk : full.Means src t id key) :
      Valid src t ctx start (.Method ms star id question bang)
        (fun ts ps ty => .declaration (Full.Node.method ctx start.val mods
          (full.functionStar (full.project ctx) star) key
          (full.objectQuestion (full.project ctx) question)
          (full.objectBang (full.project ctx) bang) ts ps ty))

structure Head.Valid (src : Source) (t : full.Parser) (ctx : Initial.Context) (head : Head)
    (build : Full.FunctionBuilder) (types : Option Full.Delimited) : Prop where
  own : Owner.Valid src t ctx head.key.start head.key.owner build
  typesRel : full.resolveOptionalItems src (full.decode src t.nodes.val) head.types =
    some (types.map Full.Delimited.items)

structure Tail.Valid (src : Source) (t : full.Parser) (ctx : Initial.Context) (tail : Tail)
    (build : Full.FunctionBuilder) (types : Option Full.Delimited) (ps : Full.Delimited) : Prop where
  head : tail.head.Valid src t ctx build types
  params : full.ItemsRel src t tail.parameters ps.items tail.parameters.span.stop.val
  bound : tail.pos.val ≤ src.length

variable {src : Source} {s t : full.Parser} {ctx : Initial.Context} {tail : Tail}
  {build : Full.FunctionBuilder} {types : Option Full.Delimited} {ps : Full.Delimited}
  {owner : Owner} {start : Usize}

theorem Owner.Valid.grow (h : Owner.Valid src s ctx start owner build)
    (hp : s.nodes.val <+: t.nodes.val) : Owner.Valid src t ctx start owner build := by
  cases h with
  | declaration hn => exact .declaration (arrow.optional_grow hn hp)
  | expression hn => exact .expression (arrow.optional_grow hn hp)
  | classConstructor => exact .classConstructor
  | accessor hm hk hs => exact .accessor (full.resolveOptionalItems_grow hm hp) (hk.grow hp) hs
  | method hm hk => exact .method (full.resolveOptionalItems_grow hm hp) (hk.grow hp)

theorem Owner.Valid.target (h : Owner.Valid src t ctx start owner build)
    (ts : Option Full.Delimited) (args : Full.Delimited) (ty : Option Full.Node) :
    owner.expression = expressionTarget (build ts args ty) := by
  cases h <;> rfl

theorem Head.Valid.grow {head : Head} (h : head.Valid src s ctx build types)
    (hp : s.nodes.val <+: t.nodes.val) : head.Valid src t ctx build types :=
  ⟨h.own.grow hp, full.resolveOptionalItems_grow h.typesRel hp⟩

theorem Tail.Valid.grow (h : tail.Valid src s ctx build types ps)
    (hp : s.nodes.val <+: t.nodes.val) : tail.Valid src t ctx build types ps :=
  ⟨h.head.grow hp, h.params.grow hp, h.bound⟩

inductive Output : Full.FunctionTarget → Option Full.Node → Nat → Full.Node → Prop where
  | declaration (f : Option Full.Node → Nat → Full.Node) (body : Option Full.Node) (stop : Nat) :
    Output (.declaration f) body stop (f body stop)
  | expression (f : Full.Node → Full.Node) (body : Full.Node) (stop : Nat)
      (same : body.span.stop = stop) :
    Output (.expression f) (some body) stop (f body)

end seedbed_typescript.parser.driver.function_signature
