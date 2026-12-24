import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ObjectFieldRun

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {ctx : Context} {pos d : Nat} {extra : Rule → Bool} {call : Call Value}

private theorem eval_dataKey (ident : Body .property Node) :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos (dataKey ident) =
      bindReply (objectFirst src ctx pos) fun first p =>
        bindReply (objectMods src ctx p d extra) fun mods q =>
          bindReply (Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx q ident) fun key m =>
            bindReply (objectMarks src ctx m true) fun marks u => .hit (first, mods, key, marks) u {} := by
  simp only [dataKey, Doc.eval_seq, eval_objectFirst (src := src), eval_objectMods (src := src), eval_objectQuestion (src := src),
    eval_objectBang (src := src), objectMarks, bindReply_assoc, bindReply_pure]

private theorem eval_dataOperand :
    Doc.eval src.entry src.bytes call ctx pos dataOperand = cutReply pos
      (call .assignment_expression ((ctx.enter .allowIn).enter .freshAssignment) pos) := by
  rw [dataOperand, Doc.eval_cut, Doc.eval_within, Doc.eval_within, Doc.eval_ref]

private def defaultEnd (src : Read.Input) (ctx : Context) (p : Nat) (call : Call Value)
    (field : ObjectField) : Reply Node :=
  bindReply (importToken src ctx p .equal) fun e q =>
    dataValue ctx q call field (some (Node.inContext ctx e.span .equalsToken .nil))

private def shortEnd (src : Read.Input) (ctx : Context) (p : Nat) (field : ObjectField) : Reply Node :=
  bindReply (negativeReply p (importToken src ctx p .colon)) fun _ q => .hit (field.bare ctx q) q {}

private theorem eval_dataDefault :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos dataDefault =
      markReply .property "default" pos
        (bindReply (Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
          (dataKey (.ref .identifier_reference))) fun parts q =>
          defaultEnd src ctx q (Read.run (incremental extra) src d)
            ⟨parts.1.span.start, parts.2.1, parts.2.2.1, parts.2.2.2.1, parts.2.2.2.2⟩) := by
  rw [dataDefault, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [tokenNode, Doc.eval_importMap, Doc.eval_seq, Doc.eval_map, eval_importToken (src := src) (k := .equal) (by decide),
    eval_dataOperand (src := src), Doc.eval_here, bindReply_assoc, bindReply_pure]
  rfl

private theorem eval_dataShort :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos dataShort =
      markReply .property "shorthand" pos
        (bindReply (Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
          (dataKey (.ref .identifier_reference))) fun parts q =>
          shortEnd src ctx q
            ⟨parts.1.span.start, parts.2.1, parts.2.2.1, parts.2.2.2.1, parts.2.2.2.2⟩) := by
  rw [dataShort, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, Doc.eval_map, Doc.eval_negative, eval_importToken (src := src) (k := .colon) (by decide),
    Doc.eval_here, bindReply_assoc, bindReply_pure]
  rfl

private theorem eval_dataAssign :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos dataAssign =
      markReply .property "assignment" pos
        (bindReply (Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos
          (dataKey (.ref .property_name))) fun parts q =>
          bindReply (cutReply q (importToken src ctx q .colon)) fun _ v =>
            dataValue ctx v (Read.run (incremental extra) src d)
              ⟨parts.1.span.start, parts.2.1, parts.2.2.1, parts.2.2.2.1, parts.2.2.2.2⟩ none) := by
  rw [dataAssign, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, Doc.eval_cut, eval_importToken (src := src) (k := .colon) (by decide),
    eval_dataOperand (src := src), bindReply_assoc, bindReply_pure]
  rfl

private theorem dataTail_eq (field : ObjectField) (p : Nat) (first : Derivation) (named : Reply Node) :
    choiceReply (markReply .property "default" pos
      (prependReply first (defaultEnd src ctx p call field)))
      (choiceReply (markReply .property "shorthand" pos
        (prependReply first (shortEnd src ctx p field))) named) =
      dataTail src ctx pos call field p first named := by
  simp only [defaultEnd, shortEnd, dataTail, importToken]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p .normal with
  | error => rfl
  | ok t =>
    by_cases eq : t.kind = .equal
    · simp only [ite_eq_left eq, import_bind_hit, prependReply_append, dataValue]
      cases call .assignment_expression ((ctx.enter .allowIn).enter .freshAssignment) t.span.stop with
      | hit => rfl
      | fail why => cases why <;> rfl
    by_cases co : t.kind = .colon
    · simp only [ite_eq_right eq, ite_eq_left co]
      rfl
    simp only [ite_eq_right eq, ite_eq_right co, negativeReply, bindReply_pure]
    simp [choiceReply, markReply, prependReply, bindReply, Derivation.append]

theorem eval_dataPart :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src d) ctx pos dataPart = dataReply src ctx pos d extra := by
  rw [dataPart, Doc.eval_choice, Doc.eval_choice, eval_dataDefault (src := src), eval_dataShort (src := src), eval_dataAssign (src := src)]
  simp only [eval_dataKey (src := src), Doc.eval_ref, bindReply_assoc, bindReply_pure, objectFirst, dataReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    simp only [bindReply_pure]
    cases objectMods src ctx pos d extra with
    | fail why => cases why <;> rfl
    | hit mods p tr =>
      simp only [import_bind_hit, dataAfterMods]
      cases Read.run (incremental extra) src d .identifier_reference ctx p with
      | fail why => cases why <;> rfl
      | hit key q trail =>
        simp only [import_bind_hit, prependReply_append]
        cases hs : objectMarks src ctx q true with
        | fail why => cases why <;> first | rfl | exact False.elim (objectMarks_committed hs)
        | hit marks m first =>
          have assoc : (tr.append trail).append first = tr.append (trail.append first) := by
            simp [Derivation.append]
          simp only [import_bind_hit, prependReply_append, assoc]
          exact dataTail_eq _ _ _ _

end Spec.TypeScript.Full
