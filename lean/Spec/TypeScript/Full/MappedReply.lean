import Spec.TypeScript.Full.ReadJump
import Spec.TypeScript.Full.MappedAheadRun
import Spec.TypeScript.Full.ArrayItemsRun
import Spec.TypeScript.Full.JumpRun
import Spec.TypeScript.Full.TypeCloseRun

namespace Spec.TypeScript.Full

open Initial

structure MappedFields where
  start : Nat
  readonly : Option Node
  param : Node
  remap : Option Node
  question : Option Node
  ty : Option Node

structure MappedInput where
  src : Read.Input
  depth : Nat
  extra : Rule → Bool
  ctx : Context

namespace MappedInput

abbrev call (r : MappedInput) := Read.run (incremental r.extra) r.src r.depth

def close (r : MappedInput) (f : MappedFields) (members : Items Node) (pos : Nat) : Reply Node :=
  bindReply (typeCloseReply r.src r.ctx pos .rightBrace) fun right stop =>
    .hit (Node.mapped r.ctx ⟨f.start, right.span.stop⟩ f.readonly f.param f.remap f.question f.ty members)
      stop {}

def members (r : MappedInput) (f : MappedFields) (pos : Nat) : Reply Node :=
  bindReply (r.call .type_member_list r.ctx pos) (r.close f)

def ending (r : MappedInput) (f : MappedFields) (pos : Nat) : Reply Node :=
  bindReply (Read.checkedStopReply r.src r.ctx pos r.depth) (fun _ q => r.members f q)

def annotation (r : MappedInput) (start : Nat) (ro : Option Node) (param : Node)
    (name marker : Option Node) (pos : Nat) : Reply Node :=
  bindReply (optReply pos (r.call .annotation r.ctx pos)) fun ty q =>
    r.ending ⟨start, ro, param, name, marker, ty⟩ q

def marker (r : MappedInput) (start : Nat) (ro : Option Node) (param : Node)
    (name : Option Node) (pos : Nat) : Reply Node :=
  bindReply (optReply pos (Read.run grammar r.src r.depth .optional_modifier r.ctx pos))
    (r.annotation start ro param name)

def bracket (r : MappedInput) (start : Nat) (ro : Option Node) (param : Node)
    (name : Option Node) (pos : Nat) : Reply Node :=
  bindReply (typeCloseReply r.src r.ctx pos .rightBracket) (fun _ q => r.marker start ro param name q)

def remap (r : MappedInput) (start : Nat) (ro : Option Node) (param : Node) (pos : Nat) : Reply Node :=
  bindReply (optReply pos (r.call .remap r.ctx pos)) (r.bracket start ro param)

def parameter (r : MappedInput) (start : Nat) (ro : Option Node) (pos : Nat) : Reply Node :=
  bindReply (cutReply pos (r.call .mapped_type_parameter r.ctx pos)) (r.remap start ro)

def binder (r : MappedInput) (start : Nat) (ro : Option Node) (pos : Nat) : Reply Node :=
  bindReply (typeCloseRequired r.src r.ctx pos .leftBracket)
    (fun _ q => r.parameter start ro q)

def front (r : MappedInput) (left : Token) : Reply Node :=
  bindReply (optReply left.span.stop (Read.run grammar r.src r.depth .readonly_modifier r.ctx left.span.stop))
    (r.binder left.span.start)

theorem close_committed (r : MappedInput) (f : MappedFields) (ms : Items Node) (p : Nat) :
    r.close f ms p ≠ .fail .miss := by
  rw [close]
  cases hs : typeCloseReply r.src r.ctx p .rightBrace with
  | fail why => cases why <;> first | exact fun _ => typeCloseReply_committed hs | (intro h; cases h)
  | hit => intro h; cases h

end MappedInput

def mappedCover (pos anchor : Nat) (first : Derivation) (rest : Reply Node) : Reply Node :=
  markReply .mapped_type "braces" pos (prependReply first (cutReply anchor rest))

def mappedTypeReply (src : Read.Input) (d : Nat) (extra : Rule → Bool) (ctx : Context)
    (pos : Nat) : Reply Node :=
  match mappedOpening src ctx pos with
  | none => .fail .miss
  | some left => mappedCover pos left.span.stop {tokens := [left]}
      ((MappedInput.mk src d extra ctx).front left)

theorem mappedCover_hit {α : Type} (pos anchor : Nat) (first : Derivation)
    (v : α) (q : Nat) (tr : Derivation) (cont : α → Nat → Reply Node) :
    mappedCover pos anchor first (bindReply (.hit v q tr) cont) =
      mappedCover pos anchor (first.append tr) (cont v q) := by
  cases h : cont v q with
  | fail why => cases why <;> simp [mappedCover, bindReply, h, cutReply, markReply, prependReply]
  | hit => simp [mappedCover, bindReply, h, cutReply, markReply, prependReply, Derivation.append]

theorem mappedCover_opt_none {α : Type} (pos anchor : Nat) (first : Derivation) (q : Nat)
    (cont : Option α → Nat → Reply Node) :
    mappedCover pos anchor first (bindReply (optReply q (.fail .miss)) cont) =
      mappedCover pos anchor first (cont none q) := by rw [optReply, bindReply_pure]

end Spec.TypeScript.Full
