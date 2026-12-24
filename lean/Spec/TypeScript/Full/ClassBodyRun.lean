import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.InterfaceRun
import Spec.TypeScript.Full.ArrayItemsRun

namespace Spec.TypeScript.Full

open Initial

def classClose (src : Read.Input) (ctx : Context) (start : Nat)
    (items : Items Node) (pos : Nat) : Reply Delimited :=
  bindReply (typeCloseRequired src ctx pos .rightBrace) fun last q =>
    .hit ⟨⟨start, last.span.stop⟩, items⟩ q {}

def classMembersRest (src : Read.Input) (ctx : Context) (call : Call Value)
    (start inside pos : Nat) (values : List Node) (fuel : Nat) : Reply Delimited :=
  bindReply (decoratorRest (call .class_element ctx) inside pos values fuel)
    (classClose src ctx start)

def classBodyReply (src : Read.Input) (ctx : Context) (pos d : Nat) (extra : Rule → Bool) :
    Reply Delimited :=
  markReply .class_body "braces" pos
    (bindReply (importToken src ctx pos .leftBrace) fun left p =>
      classMembersRest src ctx (Read.run (incremental extra) src d)
        left.span.start p p [] (src.bytes.length - p + 1))

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start inside d : Nat}
  {extra : Rule → Bool}

theorem cut_classGather {read : Nat → Reply Node} {values : List Node} {fuel : Nat} :
    cutReply start (decoratorRest read inside pos values fuel) =
      decoratorRest read inside pos values fuel := by
  apply import_cut_stable
  rw [decoratorRest]
  cases hg : gather read pos fuel with
  | hit => simp
  | fail why =>
    cases why <;> simp
    exact False.elim (gather_committed hg)

private def classBodyMembers : Body .class_body (Items Node) :=
  .map (fun (p, xs, q) => Items.mk ⟨p, q⟩ xs false)
    (.seq .here (.seq (.many (.ref .class_element)) .here))

private theorem eval_classMembers :
    Doc.eval src.entry src.bytes call ctx pos classBodyMembers =
      decoratorRest (call .class_element ctx) pos pos [] (src.bytes.length - pos + 1) := by
  simp only [classBodyMembers, Doc.eval_map, Doc.eval_seq, Doc.eval_ref, Doc.eval_here, Doc.eval_many, bindReply_assoc,
    bindReply_pure, decoratorRest]
  cases gather (call .class_element ctx) pos (src.bytes.length - pos + 1) <;>
    simp [bindReply, Derivation.append]

theorem run_incremental_class_body (d : Nat) (on : extra .class_body = true) :
    Read.run (incremental extra) src (d + 1) .class_body ctx pos =
      classBodyReply src ctx pos d extra := by
  rw [Read.incremental_step (body := classBody) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos classBody = _
  rw [classBody, Doc.eval_tag, ite_eq_left (by rfl)]
  change markReply .class_body "braces" pos
    (Doc.eval (owner := .class_body) src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
      (.map (fun e => Delimited.mk e.span e.value)
        (.delimited (tok .leftBrace) classBodyMembers (requiredRight .rightBrace)))) = _
  simp only [Form.delimited, Doc.eval_map, Doc.eval_seq, Doc.eval_cut, eval_classMembers (src := src),
    eval_importToken (src := src) (by decide : TokenKind.leftBrace ≠ .eof),
    eval_importRequired (src := src) (by decide : TokenKind.rightBrace ≠ .eof), import_cut_required,
    cut_classGather, bindReply_assoc, bindReply_pure, classBodyReply, classMembersRest,
    Enclosed.span]
  rfl

end Spec.TypeScript.Full
