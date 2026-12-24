import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadMeta
import Spec.TypeScript.Full.MetaEval
import Spec.TypeScript.Full.AccessFollowRun

namespace Spec.TypeScript.Full

open Initial

inductive AccessSite where
  | member | left

def AccessSite.rule : AccessSite → Rule
  | .member => .member_expression
  | .left => .left_hand_side

def accessChild {α : Type} (site : AccessSite) (label : String) (pos : Nat)
    (action : α → Access) : Reply α → Reply AccessGroup
  | .fail why => .fail why
  | .hit value q first =>
    .hit (.inl ⟨action value, q⟩) q
      { first with marks := ⟨site.rule, label, pos, q⟩ :: first.marks }

def accessOptional (ctx : Context) (site : AccessSite) (call : Call Value) (pos : Nat) :
    Reply AccessGroup :=
  match site with
  | .member => .fail .miss
  | .left =>
    match call .optional_chain ctx pos with
    | .fail why => .fail why
    | .hit chain q first =>
      .hit (.inr chain) q
        { first with marks := ⟨.left_hand_side, "optional", pos, q⟩ :: first.marks }

def accessStrict (ctx : Context) (site : AccessSite) (call : Call Value) (pos : Nat) :
    Reply AccessGroup :=
  match call .type_arguments ctx pos with
  | .fail .miss | .hit .. => accessOptional ctx site call pos
  | .fail why => .fail why

def accessPreview (ctx : Context) (site : AccessSite) (call : Call Value) (pos : Nat) :
    Reply AccessGroup :=
  if ctx.flags.typeProbe then accessOptional ctx site call pos
  else
    match call .type_arguments_in_expression (ctx.enter .typeProbe) pos with
    | .hit .. => accessStrict ctx site call pos
    | .fail why =>
      match why.speculate with
      | .miss => accessOptional ctx site call pos
      | bad => .fail bad

def AccessSite.optional : AccessSite → Bool
  | .member => false
  | .left => true

def accessInstantiation (src : Read.Input) (ctx : Context) (site : AccessSite) (call : Call Value)
    (pos : Nat) (args : Delimited) (q : Nat) (tr : Derivation) : Reply AccessGroup :=
  match instantiationCheck src ctx call site.optional q with
  | .ok _ => .fail (.syntaxError args.span.start)
  | .error .miss =>
    .hit (.inl ⟨.instantiation args.items, q⟩) q
      { tr with marks := ⟨site.rule, "instantiation", pos, q⟩ :: tr.marks }
  | .error why => .fail why

def accessAngles (src : Read.Input) (ctx : Context) (site : AccessSite) (call : Call Value) (pos : Nat) :
    Reply AccessGroup :=
  match call .type_arguments_in_expression ctx pos with
  | .fail .miss => accessPreview ctx site call pos
  | .fail why => .fail why
  | .hit args q tr => accessInstantiation src ctx site call pos args q tr

def accessBang (src : Read.Input) (ctx : Context) (site : AccessSite) (call : Call Value) (pos : Nat) :
    Reply AccessGroup :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .bang ∧ t.precedingLineBreak = false then
      .hit (.inl ⟨.nonNull, t.span.stop⟩) t.span.stop
        ⟨[t], [⟨site.rule, "non_null", pos, t.span.stop⟩]⟩
    else accessAngles src ctx site call pos

def accessTagged (src : Read.Input) (ctx : Context) (site : AccessSite) (call : Call Value) (pos : Nat) :
    Reply AccessGroup :=
  choiceReply (accessChild site "tagged" pos .tagged (call .tagged_template ctx pos))
    (accessBang src ctx site call pos)

def accessElement (src : Read.Input) (ctx : Context) (site : AccessSite) (call : Call Value) (pos : Nat) :
    Reply AccessGroup :=
  if ctx.flags.decorator then accessTagged src ctx site call pos
  else choiceReply (accessChild site "element" pos .element (call .element_access ctx pos))
    (accessTagged src ctx site call pos)

def accessProperty (src : Read.Input) (ctx : Context) (site : AccessSite) (call : Call Value)
    (pos : Nat) (dot : Token) : Reply AccessGroup :=
  accessChild site "property" pos .property (prependReply {tokens := [dot]}
    (Read.requiredPropertyReply src ctx dot.span.stop (call .property_access ctx dot.span.stop)))

def accessMember (src : Read.Input) (ctx : Context) (site : AccessSite) (call : Call Value) (pos : Nat) :
    Reply AccessGroup :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok t =>
    if t.kind = .dot then accessProperty src ctx site call pos t
    else accessElement src ctx site call pos

def accessStep (src : Read.Input) (ctx : Context) (site : AccessSite) (call : Call Value) (pos : Nat) :
    Reply AccessGroup :=
  match site with
  | .member => accessMember src ctx .member call pos
  | .left =>
    choiceReply (accessChild .left "call" pos (fun (args : Delimited) => .call args.items)
      (call .arguments ctx pos)) (accessMember src ctx .left call pos)

end Spec.TypeScript.Full
