import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.OptionalActionRun

namespace Spec.TypeScript.Full

open Initial

inductive OptionalSite where
  | first | tagged | member
  deriving DecidableEq

def OptionalSite.rule : OptionalSite → Rule
  | .first => .optional_suffix
  | .tagged | .member => .optional_chain

def optionalProperty (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat)
    (site : OptionalSite) : Reply Access :=
  match site with
  | .first => markReply .optional_suffix "property" pos (optionalName src ctx call pos true)
  | .tagged => .fail .miss
  | .member =>
    match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | .error e => .fail (.lexical e)
    | .ok t =>
      if t.kind = .dot then markReply .optional_chain "property" pos
        (prependReply {tokens := [t]} (optionalName src ctx call t.span.stop false))
      else .fail .miss

def optionalChild {α : Type} (site : OptionalSite) (label : String) (pos : Nat)
    (view : α → Access) (child : Reply α) (fallback : Reply Access) : Reply Access :=
  choiceReply (markReply site.rule label pos (optionalMap view child)) fallback

def optionalMemberEnd (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat) : Reply Access :=
  let property := optionalProperty src ctx call pos .member
  if ctx.flags.decorator then property
  else optionalChild .member "element" pos .element (call .element_access ctx pos) property

def optionalFallback (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat)
    (site : OptionalSite) : Reply Access :=
  match site with
  | .member => optionalMemberEnd src ctx call pos
  | _ => optionalProperty src ctx call pos site

def optionalTyped (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat)
    (site : OptionalSite) : Reply Access :=
  let rest := optionalFallback src ctx call pos site
  let tag := optionalGeneric src ctx call pos true false
  let args := optionalGeneric src ctx call pos false
  match site with
  | .first => choiceReply (markReply .optional_suffix "generic_tagged" pos tag)
      (choiceReply (markReply .optional_suffix "generic_call" pos (args true)) rest)
  | .tagged => markReply .optional_chain "tagged" pos tag
  | .member => choiceReply (markReply .optional_chain "call" pos (args false)) rest

def optionalTag (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat)
    (site : OptionalSite) :=
  optionalChild site "tagged" pos .tagged (call .tagged_template ctx pos)
    (optionalTyped src ctx call pos site)

def optionalElement (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat) :=
  optionalChild .first "element" pos .element (call .element_access ctx pos)
    (optionalTag src ctx call pos .first)

def optionalCall (ctx : Context) (call : Call Value) (pos : Nat) (site : OptionalSite)
    (rest : Reply Access) :=
  optionalChild site "call" pos (fun args : Delimited => .call args.items)
    (call .arguments ctx pos) rest

def optionalAction (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat) :
    OptionalSite → Reply Access
  | .first => optionalCall ctx call pos .first (optionalElement src ctx call pos)
  | .tagged => optionalTag src ctx call pos .tagged
  | .member => optionalCall ctx call pos .member (optionalTyped src ctx call pos .member)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem optionalTyped_fail {why : Failure} (site : OptionalSite)
    (miss : optionalAngles ctx call pos = .fail why) :
    optionalTyped src ctx call pos site =
      choiceReply (.fail why) (optionalFallback src ctx call pos site) := by
  cases site <;> cases why <;> simp only [optionalTyped, optionalGeneric, miss, bindReply] <;> rfl

theorem optionalTyped_hit {types : Delimited} {q : Nat} {tr : Derivation} (site : OptionalSite)
    (hit : optionalAngles ctx call pos = .hit types q tr) :
    optionalTyped src ctx call pos site =
      let tag := prependReply tr (optionalMap (.genericTagged types.items)
        (call .tagged_template ctx q))
      let args := fun required => prependReply tr
        (optionalMap (fun x : Delimited => .genericCall types.items x.items)
          (optionalArgs src ctx call q required))
      let rest := optionalFallback src ctx call pos site
      match site with
      | .first => choiceReply (markReply .optional_suffix "generic_tagged" pos tag)
          (markReply .optional_suffix "generic_call" pos (args true))
      | .tagged => markReply .optional_chain "tagged" pos tag
      | .member => choiceReply (markReply .optional_chain "call" pos (args false)) rest := by
  cases site <;> simp only [optionalTyped, optionalGeneric, hit, bindReply, ↓reduceIte]
  · unfold optionalArgs
    cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal with
    | error => cases call .tagged_template ctx q <;> rfl
    | ok t =>
      by_cases hk : t.kind = .leftParen <;> simp only [hk, ↓reduceIte]
      · cases call .arguments ctx q with
        | fail why => cases why <;> cases call .tagged_template ctx q <;> rfl
        | hit => cases call .tagged_template ctx q <;> rfl
      · cases call .tagged_template ctx q <;> rfl
  · cases call .tagged_template ctx q <;> rfl
  · unfold optionalArgs
    cases call .arguments ctx q <;> rfl

theorem run_incremental_optional_suffix (d : Nat) (on : extra .optional_suffix = true) :
    Read.run (incremental extra) src (d + 1) .optional_suffix ctx pos =
      optionalAction src ctx (Read.run (incremental extra) src d) pos .first := by
  rw [Read.incremental_step on (JavaScript.grammar_optional_suffix src.language) (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
    (optionalSuffix src.language.typed) = _
  simp only [optionalSuffix, taggedSuffix, plainCall, Doc.eval_choice, Doc.eval_tag, eval_optionalMap (src := src),
    Doc.eval_ref, eval_genericTag (src := src), eval_genericCall (src := src), eval_optionalName (src := src)]
  rfl

end Spec.TypeScript.Full
