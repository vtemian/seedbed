import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ArrayBindingRun
import Spec.TypeScript.Full.CompoundClose
import Spec.TypeScript.Full.SpreadRun
import Spec.TypeScript.Full.TupleListStep
import Spec.TypeScript.Full.TypeMemberEval

namespace Spec.TypeScript.Full

open Initial

def compoundReply (f : CompoundForm) (src : Read.Input) (ctx : Context) (pos : Nat)
    (read : Nat → Reply (Items Node)) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok left =>
    if left.kind = f.opening then
      markReply f.rule f.label.val pos (prependReply {tokens := [left]}
        (bindReply (cutReply left.span.stop (read left.span.stop))
          (compoundClose f src ctx left.span.start)))
    else .fail .miss

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start d fuel : Nat}
  {items : Items Node} {extra : Rule → Bool}

theorem compoundBindHit {α β : Type} (x : α) (q : Nat) (tr : Derivation)
    (next : α → Nat → Reply β) :
    bindReply (.hit x q tr) next = prependReply tr (next x q) := by
  cases h : next x q <;> simp [bindReply, h, prependReply]

private theorem eval_compoundMap {α : Type} {r : Rule} (build : Context → α → Node)
    (body : Body r α) :
    Doc.eval src.entry src.bytes call ctx pos (.mapWithContext build body) =
      Doc.eval src.entry src.bytes call ctx pos (.map (build ctx) body) := by
  rw [Doc.eval_mapWithContext, Doc.eval]
  rfl

private theorem eval_compound {α : Type} (f : CompoundForm) (inner : Body f.rule (Items α))
    (pack : Items α → Items Node) :
    Doc.eval src.entry src.bytes call ctx pos (.tag f.label (.mapWithContext (fun c e =>
      f.build c e.span (pack e.value)) (.delimited (tok f.opening) inner
        (typeClose f.closing (requiredRight f.closing))))) =
    compoundReply f src ctx pos (fun p => compoundItems pack (Doc.eval src.entry src.bytes call ctx p inner)) := by
  have on : enabled f.rule f.label ctx = true := by cases f <;> rfl
  rw [Doc.eval_tag, ite_eq_left on, eval_compoundMap (src := src), compoundReply]
  simp only [Form.delimited, Doc.eval_map, Doc.eval_seq, Doc.eval_cut, bindReply_assoc, bindReply_pure,
    Enclosed.span, eval_compoundClose (src := src)]
  rw [tok, Doc.eval]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok left =>
    by_cases hk : left.kind = f.opening
    · have he : left.kind ≠ .eof := by rw [hk]; cases f <;> decide
      simp only [ite_eq_left (And.intro hk he), ite_eq_left hk, compoundBindHit]
      cases Doc.eval src.entry src.bytes call ctx left.span.stop inner with
      | fail why => cases why <;> rfl
      | hit xs q tr =>
        simp only [compoundItems, cutReply, compoundBindHit]
    · simp [hk, bindReply, markReply]

theorem run_incremental_type_literal (d : Nat) (on : extra .type_literal = true) :
    Read.run (incremental extra) src (d + 1) .type_literal ctx pos =
      compoundReply .literal src ctx pos (Read.run (incremental extra) src d .type_member_list ctx) := by
  rw [Read.incremental_step (body := typeLiteral) on rfl (by decide), Read.eval]
  let read := Read.run (incremental extra) src d
  change Doc.eval src.entry src.bytes read ctx pos typeLiteral = _
  have eq : Doc.eval src.entry src.bytes read ctx pos typeLiteral =
      compoundReply .literal src ctx pos (fun p => compoundItems id (read .type_member_list ctx p)) :=
    eval_compound (src := src) (call := read) .literal (.ref .type_member_list) id
  rw [eq]
  apply congrArg (compoundReply .literal src ctx pos)
  funext p
  change compoundItems id (read .type_member_list ctx p) = read .type_member_list ctx p
  cases read .type_member_list ctx p <;> rfl

theorem incremental_type_member_list_span {stop : Nat} {tr : Derivation}
    (hit : Read.run (incremental extra) src d .type_member_list ctx pos = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ := by
  have result := incremental_hit_full hit
  cases d with
  | zero => cases result
  | succ d =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos typeMemberList = _ at result
    exact (typeMemberList_hit result).1

theorem run_incremental_tuple_type (d : Nat) (on : extra .tuple_type = true) :
    Read.run (incremental extra) src (d + 1) .tuple_type ctx pos =
      compoundReply .tuple src ctx pos (fun p =>
        tupleList src ctx (Read.run (incremental extra) src d .tuple_element ctx) (emptyArrayItems p)) := by
  rw [Read.incremental_step (body := tupleType) on rfl (by decide), Read.eval]
  let read := Read.run (incremental extra) src d
  have eq : Doc.eval src.entry src.bytes read ctx pos tupleType = compoundReply .tuple src ctx pos (fun p =>
      compoundItems flattenTuple (Doc.eval src.entry src.bytes read ctx p (.commaItems tupleItem true true))) :=
    eval_compound (src := src) (call := read) .tuple (.commaItems tupleItem true true) flattenTuple
  change Doc.eval src.entry src.bytes read ctx pos tupleType = _
  rw [eq]
  apply congrArg (compoundReply .tuple src ctx pos)
  funext p
  exact eval_tupleList (src := src)

def tupleTail (src : Read.Input) (ctx : Context) (child : Nat → Reply Node) (start : Nat)
    (items : Items Node) : Reply Node :=
  bindReply (tupleList src ctx child items) (compoundClose .tuple src ctx start)

variable {child : Nat → Reply Node}

theorem tupleTail_cut :
    bindReply (cutReply pos (tupleList src ctx child items))
      (compoundClose .tuple src ctx start) = tupleTail src ctx child start items := by
  unfold tupleTail
  cases h : tupleList src ctx child items with
  | fail why =>
    cases why
    case miss => exact False.elim (tupleList_committed h)
    all_goals rfl
  | hit => rfl

theorem tupleTail_succ (growth : ArrayProgress src child) (valid : items.span.stop ≤ src.bytes.length) :
    tupleTail src ctx child start items =
      match tupleSlot src ctx items.span.stop with
      | .lexical e => .fail (.lexical e)
      | .strict offset => .fail (.syntaxError offset)
      | .element => bindReply (tupleRead src ctx child items) (compoundClose .tuple src ctx start)
      | .done => compoundClose .tuple src ctx start items items.span.stop
      | .hole c => prependReply {tokens := [c]} (tupleTail src ctx child start
          (pushArray items (Node.missingType ctx items.span.stop) c.span.stop true)) := by
  rw [tupleTail, tupleList_step growth valid]
  cases tupleSlot src ctx items.span.stop with
  | hole => exact bind_prepend ..
  | done => exact bindReply_pure ..
  | _ => rfl

end Spec.TypeScript.Full
