import Proofs.TypeScript.Parser.SequenceEval

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

def attachedReply (src : Source) (ctx : Context) (depth pos : Nat) :
    Reply (Option Initial.Delimited) :=
  let call := run grammar src depth
  optReply pos (bindReply (eval (owner := .type) src call ctx pos
    (.look (.guard (fun _ t => !t.precedingLineBreak) (.tok .typeDelimiter .less))))
    fun _ q => call .type_arguments ctx q)

def referenceReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply Node :=
  markReply .type "reference" pos
    (bindReply (eval (owner := .type) src (run grammar src depth) ctx pos
       (Initial.identAs .genericType)) fun name start =>
     bindReply (attachedReply src ctx depth start) fun args stop =>
     .hit (.mk ⟨name.span.start, stop⟩ (.typeReference name (args.map Initial.Delimited.items))) stop {})

def typeReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply Node :=
  match eval (owner := .type) src (run grammar src depth) ctx pos (.tok .normal .kwNumber) with
  | .fail .miss => referenceReply src ctx depth pos
  | .fail reason => .fail reason
  | .hit t q tr => .hit (.mk t.span .numberKeyword) q
      { tr with marks := ⟨.type, "number", pos, q⟩ :: tr.marks }

private theorem bindReply_right {α : Type} (arg : Reply α) :
    bindReply arg (fun x q => .hit x q {}) = arg := by
  cases arg <;> simp [bindReply, Derivation.append]

theorem run_type (src : Source) (ctx : Context) (depth pos : Nat) :
    run grammar src (depth + 1) .type ctx pos = typeReply src (ctx.enter .type) depth pos := by
  change eval (owner := .type) src (run grammar src depth) (ctx.enter .type) pos
    (.choice
      (.tag ⟨"number", by decide⟩
        (.map (fun t => Node.mk t.span .numberKeyword) (.tok .normal .kwNumber)))
      (.tag ⟨"reference", by decide⟩
        (.map (fun (name, args, stop) =>
          Node.mk ⟨name.span.start, stop⟩ (.typeReference name (args.map Initial.Delimited.items)))
          (Initial.identAs .genericType ⋄ opt (.map Prod.snd
            (.look (.guard (fun _ t => !t.precedingLineBreak) (.tok .typeDelimiter .less)) ⋄
             .ref .type_arguments)) ⋄ .here)))) = _
  rw [eval, eval_tag, ite_eq_left (by rfl), eval_tag, ite_eq_left (by rfl)]
  simp only [eval_map, eval_seq, eval_ref, eval_opt, eval_here, bindReply_assoc, bindReply_pure,
    bindReply_right]
  unfold typeReply
  cases eval (owner := .type) src (run grammar src depth) (ctx.enter .type) pos (.tok .normal .kwNumber) with
  | hit => simp [bindReply, markReply, Derivation.append]
  | fail reason => cases reason <;> rfl

end seedbed_typescript.parser.types
