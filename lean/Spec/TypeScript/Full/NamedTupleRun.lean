import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadPrimaries
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.NameEval
import Spec.TypeScript.Full.TupleLabelRun

namespace Spec.TypeScript.Full

open Initial

private def tupleParts : Body .named_tuple_member (Node × Option Node × Node) :=
  .choice (namedTuplePart ⟨"optional", by decide⟩
      (.map some (tokenNode .question .questionToken .nil)))
    (namedTuplePart ⟨"name", by decide⟩ (.map (fun _ => none) .here))

private def tuplePartsReply (src : Read.Input) (ctx : Context) (pos : Nat)
    (dots : Option Token) (child : Nat → Reply Node) : Reply (Node × Option Node × Node) :=
  match tupleLabelAt src ctx pos dots with
  | .error why => .fail why
  | .ok l =>
    match cutReply l.colon.span.stop (tupleOperandReply src ctx l.colon.span.stop
        (child l.colon.span.stop)) with
    | .fail why => .fail why
    | .hit value stop body =>
      let name := Node.inContext ctx l.name.span .identifier (.derived .nil)
      let question := l.question.map (fun q => Node.inContext ctx q.span .questionToken .nil)
      let label := if l.question.isSome then "optional" else "name"
      .hit (name, question, value) stop
        ⟨l.name :: (l.question.toList ++ l.colon :: body.tokens),
          ⟨.named_tuple_member, label, pos, stop⟩ ::
          ⟨.property_identifier, "name", pos, l.name.span.stop⟩ :: body.marks⟩

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

private theorem tuple_parts (dots : Option Token)
    (prop : call .property_identifier ctx pos =
      nameReply .property_identifier ctx pos NameRole.property.accepts (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal)) :
    Doc.eval src.entry src.bytes call ctx pos tupleParts =
      tuplePartsReply src ctx pos dots (call .tuple_element_type ctx) := by
  have optional : enabled .named_tuple_member ⟨"optional", by decide⟩ ctx = true := rfl
  have plain : enabled .named_tuple_member ⟨"name", by decide⟩ ctx = true := rfl
  simp only [tupleParts, namedTuplePart, Doc.eval_choice, Doc.eval_tag, optional, plain, ↓reduceIte,
    Doc.eval_map, Doc.eval_seq, Doc.eval_ref, prop, tuplePartsReply, tupleLabelAt, tokenNode,
    Doc.eval_mapWithContext, Doc.eval_here, Doc.eval_cut, eval_tupleOperand (src := src)]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok word =>
    cases hw : NameRole.property.accepts word.kind with
    | false => simp [nameReply, hw, choiceReply, markReply, bindReply]
    | true =>
      simp only [nameReply, hw, ↓reduceIte, bindReply, tupleQuestion]
      cases hq : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes word.span.stop .normal with
      | error => simp [Doc.eval, tok, hq, choiceReply, markReply]
      | ok q =>
        by_cases mark : q.kind = .question
        · have ne : q.kind ≠ .eof := by rw [mark]; decide
          have nc : q.kind ≠ .colon := by rw [mark]; decide
          simp only [ite_eq_left mark, tupleColon, tok, Doc.eval, hq, ite_eq_left (And.intro mark ne),
            ite_eq_right (show ¬(q.kind = .colon ∧ q.kind ≠ .eof) from fun p => nc p.1),
            markReply, choiceReply]
          cases hc : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q.span.stop .normal with
          | error => rfl
          | ok c =>
            by_cases colon : c.kind = .colon
            case neg => simp [colon]
            have nz : c.kind ≠ .eof := by rw [colon]; decide
            simp only [ite_eq_left colon, ite_eq_left (And.intro colon nz)]
            cases tupleOperandReply src ctx c.span.stop (call .tuple_element_type ctx c.span.stop) with
            | fail why => cases why <;> rfl
            | hit => simp [cutReply, Derivation.append]
        · simp only [ite_eq_right mark, tok, Doc.eval, hq, markReply,
            ite_eq_right (show ¬(q.kind = .question ∧ q.kind ≠ .eof) from fun p => mark p.1),
            choiceReply]
          by_cases colon : q.kind = .colon
          case neg => simp [colon]
          have nz : q.kind ≠ .eof := by rw [colon]; decide
          simp only [ite_eq_left colon, ite_eq_left (And.intro colon nz)]
          cases cutReply q.span.stop (tupleOperandReply src ctx q.span.stop
            (call .tuple_element_type ctx q.span.stop)) <;>
              simp [Derivation.append]

private theorem property_result (d : Nat) :
    Read.run (incremental extra) src (d + 1) .property_identifier ctx pos =
      nameReply .property_identifier ctx pos NameRole.property.accepts (Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal) := by
  rw [← Read.run_property_identifier d]
  simp only [Read.incremental_available (r := .property_identifier) rfl]

private theorem tupleLabelAt_dots {dots : Option Token} {l : TupleLabel}
    (hit : tupleLabelAt src ctx pos dots = .ok l) : l.dots = dots := by
  unfold tupleLabelAt at hit
  split at hit
  · contradiction
  split at hit
  · unfold tupleQuestion at hit
    split at hit
    · contradiction
    split at hit
    · unfold tupleColon at hit
      split at hit
      · contradiction
      split at hit <;> cases hit
      rfl
    · split at hit <;> cases hit
      rfl
  · contradiction

private def tupleDots : Body .named_tuple_member Node :=
  .tag ⟨"rest", by decide⟩ (tokenNode .ellipsis .dotDotDotToken .nil)

theorem run_incremental_named_tuple_member (d : Nat) (on : extra .named_tuple_member = true) :
    Read.run (incremental extra) src (d + 1) .named_tuple_member ctx pos =
      namedTupleReply src ctx pos (decide (d ≠ 0)) (Read.run (incremental extra) src d .tuple_element_type ctx) := by
  rw [Read.incremental_step (body := namedTupleMember) on rfl (by decide), Read.eval]
  let read := Read.run (incremental extra) src d
  change Doc.eval src.entry src.bytes read ctx pos (.mapWithContext (fun c (dots, name, q, value) =>
    Node.namedMember c dots name q value) (.seq (opt tupleDots) tupleParts)) = _
  rw [Doc.eval_mapWithContext, Doc.eval, Doc.eval_opt, tupleDots, Doc.eval_tag]
  simp only [show enabled .named_tuple_member ⟨"rest", by decide⟩ ctx = true by rfl,
    ↓reduceIte, tokenNode, Doc.eval_mapWithContext, namedTupleReply, readTupleLabel]
  rw [tok, Doc.eval]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    cases d with
    | zero =>
      have optional : enabled .named_tuple_member ⟨"optional", by decide⟩ ctx = true := rfl
      by_cases hk : t.kind = .ellipsis <;>
        simp [hk, optReply, markReply, tupleParts, namedTuplePart, Doc.eval, read, Read.run, optional]
    | succ d =>
      simp only [markReply, optReply, read]
      by_cases hk : t.kind = .ellipsis
      · have ne : t.kind ≠ .eof := by rw [hk]; decide
        simp only [ite_eq_left hk, ite_eq_left (And.intro hk ne)]
        rw [tuple_parts (some t) (property_result d), tuplePartsReply]
        cases hl : tupleLabelAt src ctx t.span.stop (some t) with
        | error => rfl
        | ok l =>
          have hd := tupleLabelAt_dots hl
          simp only [TuplePrefix.apply, TupleLabel.nodes, TupleLabel.prefix]
          cases hr : cutReply l.colon.span.stop (tupleOperandReply src ctx l.colon.span.stop
            (Read.run (incremental extra) src (d + 1) .tuple_element_type ctx l.colon.span.stop)) with
          | fail => simp [hr]
          | hit => simp [hr, hd, TuplePrefix.build, Derivation.append]
      · simp only [ite_eq_right hk, ite_eq_right (show ¬(t.kind = .ellipsis ∧ t.kind ≠ .eof)
            from fun p => hk p.1)]
        rw [tuple_parts none (property_result d), tuplePartsReply]
        cases hl : tupleLabelAt src ctx pos none with
        | error => rfl
        | ok l =>
          have hd := tupleLabelAt_dots hl
          simp only [TuplePrefix.apply, TupleLabel.nodes, TupleLabel.prefix]
          cases hr : cutReply l.colon.span.stop (tupleOperandReply src ctx l.colon.span.stop
            (Read.run (incremental extra) src (d + 1) .tuple_element_type ctx l.colon.span.stop)) with
          | fail => simp [hr]
          | hit => simp [hr, hd, TuplePrefix.build, Derivation.append]

end Spec.TypeScript.Full
