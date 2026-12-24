import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.JsxValueRun

namespace Spec.TypeScript.Full

open Initial

def jsxAttributeNode (ctx : Context) (name : Node) (value : Option Node) : Node :=
  .inContext ctx ⟨name.span.start, (value.getD name).span.stop⟩ .jsxAttribute
    (.child name (.optional value .nil))

def jsxValueOperand (src : Read.Input) (ctx : Context) (call : Call Value) (p : Nat) : Reply Node :=
  let inner := ctx.enter (.jsx .attribute)
  recoverExpression src inner p (call .jsx_attribute_value inner p)

def jsxAttributeInit (src : Read.Input) (ctx : Context) (call : Call Value) (pos : Nat) : Reply Node :=
  markReply .jsx_attribute "value" pos (bindReply (importToken src ctx pos .equal)
    fun _ p => jsxValueOperand src ctx call p)

def jsxAfterName (src : Read.Input) (ctx : Context) (call : Call Value)
    (key : Node) (p : Nat) : Reply Node :=
  bindReply (optReply p (jsxAttributeInit src ctx call p)) fun init stop =>
    .hit (jsxAttributeNode ctx key init) stop {}

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}
  {α : Type}

theorem jsxRecovery_committed (a : Reply Node) :
    recoverExpression src ctx pos a ≠ .fail .miss := by
  unfold recoverExpression missingExpressionReply
  cases a with
  | hit => simp [choiceReply]
  | fail why => cases why <;> cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal <;> simp [choiceReply]

theorem jsxOpt_committed (a : Reply α) : optReply pos a ≠ .fail .miss := by
  cases a with
  | hit => simp [optReply]
  | fail why => cases why <;> simp [optReply]

theorem jsxMarked_bind (owner : Rule) (label : String) (start : Nat)
    (a : Reply α) (next : α → Nat → Reply Node) :
    bindReply (markReply owner label start a) next =
      match a with
      | .fail why => .fail why
      | .hit value q tr =>
        prependReply {tr with marks := ⟨owner, label, start, q⟩ :: tr.marks} (next value q) := by
  cases a with
  | fail => rfl
  | hit => exact import_bind_hit ..

theorem jsxAfterName_none (key : Node)
    (eq : importToken src ctx pos .equal = .fail .miss) :
    jsxAfterName src ctx call key pos = .hit (jsxAttributeNode ctx key none) pos {} := by
  rw [jsxAfterName, jsxAttributeInit, eq]
  rfl

theorem jsxAfterName_some (key : Node) (t : Token) (p : Nat) (tr : Derivation)
    (eq : importToken src ctx pos .equal = .hit t p tr) :
    jsxAfterName src ctx call key pos =
      match jsxValueOperand src ctx call p with
      | .fail why => .fail why
      | .hit v q rest =>
        .hit (jsxAttributeNode ctx key (some v)) q
          { (tr.append rest) with marks := ⟨.jsx_attribute, "value", pos, q⟩ :: (tr.append rest).marks } := by
  rw [jsxAfterName, jsxAttributeInit, eq, import_bind_hit]
  cases h : jsxValueOperand src ctx call p with
  | hit => simp [prependReply, markReply, optReply, bindReply, Derivation.append]
  | fail why =>
    cases why <;> try rfl
    exact False.elim (jsxRecovery_committed _ h)

theorem run_incremental_jsx_attribute (d : Nat) (on : extra .jsx_attribute = true) :
    Read.run (incremental extra) src (d + 1) .jsx_attribute ctx pos =
      if ctx.mode = .tsx then
        let read := Read.run (incremental extra) src d
        bindReply (markReply .jsx_attribute "name" pos (read .jsx_attribute_name ctx pos))
          (jsxAfterName src ctx read)
      else .fail .miss := by
  rw [Read.incremental_step (body := jsxAttribute) on rfl (by decide), Read.eval]
  change Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos jsxAttribute = _
  rw [jsxAttribute, Doc.eval_importMap, Doc.eval_seq, Doc.eval_tag]
  by_cases hm : ctx.mode = .tsx
  case neg => rw [ite_eq_right (by simp [enabled, Rule.alts, group, hm]), ite_eq_right hm]; rfl
  rw [ite_eq_left (by simp [enabled, Rule.alts, group, hm]), ite_eq_left hm]
  have value : enabled .jsx_attribute ⟨"value", by decide⟩ ctx = true := by
    simp [enabled, Rule.alts, group, hm]
  have cut (p : Nat) : cutReply p (jsxValueOperand src ctx (Read.run (incremental extra) src d) p) =
      jsxValueOperand src ctx (Read.run (incremental extra) src d) p :=
    import_cut_stable _ _ (jsxRecovery_committed _)
  have read (p : Nat) :
      Doc.eval (owner := .jsx_attribute) src.entry src.bytes (Read.run (incremental extra) src d) ctx p
        (.within (.jsx .attribute) (.choice (.ref .jsx_attribute_value) missingExpression)) =
       jsxValueOperand src ctx (Read.run (incremental extra) src d) p := by
    rw [Doc.eval_within, Doc.eval_choice, Doc.eval_ref, missingExpression_result]
    rfl
  have pure (a : Reply Node) : bindReply a (fun x p => .hit x p {}) = a := by
    cases a <;> simp [bindReply, Derivation.append]
  simp only [Doc.eval_ref, Doc.eval_opt, Doc.eval_tag, ite_eq_left value, Doc.eval_map, Doc.eval_seq, Doc.eval_cut, read, cut,
    eval_importToken (src := src) (by decide : TokenKind.equal ≠ .eof), bindReply_assoc, bindReply_pure, pure]
  rfl

end Spec.TypeScript.Full
