import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TupleEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem namedMember_children (dots question : Option Node) (name : Node) :
    (Node.namedMember ctx dots name question value).children =
      dots.toList ++ name :: (question.toList ++ [value]) := rfl

theorem namedTupleMember_hit (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos namedTupleMember = .hit value stop tr) :
    ∃ (dots : Option Node) (name : Node) (question : Option Node) (member : Node)
        (p q r : Nat) (colon : Token) (head first middle body : Derivation),
      (match dots with
       | none => p = pos ∧ head = {}
       | some node => ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .ellipsis ∧
           node = Node.inContext ctx t.span .dotDotDotToken .nil ∧ p = t.span.stop ∧
           head = ⟨[t], [⟨.named_tuple_member, "rest", pos, p⟩]⟩) ∧
      call .property_identifier ctx p = .hit name q first ∧
      (match question with
       | none => r = q ∧ middle = {}
       | some node => ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok t ∧ t.kind = .question ∧
           node = Node.inContext ctx t.span .questionToken .nil ∧ r = t.span.stop ∧
           middle = { tokens := [t] }) ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes r .normal = .ok colon ∧ colon.kind = .colon ∧
      call .tuple_element_type ctx colon.span.stop = .hit member stop body ∧
      value = Node.namedMember ctx dots name question member ∧
      tr = head.append ⟨first.tokens ++ middle.tokens ++ colon :: body.tokens,
        ⟨.named_tuple_member, if question.isSome then "optional" else "name", p, stop⟩ ::
          (first.marks ++ body.marks)⟩ := by
  dsimp only [namedTupleMember] at hit
  obtain ⟨⟨dots, name, question, member⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hit
  obtain ⟨p, head, tail, hd, ht, rfl⟩ := Doc.eval_seq_hit.mp hp
  have part : ∃ label marker,
      Doc.eval src.entry src.bytes call ctx p (namedTuplePart label marker) = .hit (name, question, member) stop tail ∧
      ((label.val = "name" ∧ marker = .map (fun _ => none) .here) ∨
        (label.val = "optional" ∧ marker = .map some (tokenNode .question .questionToken .nil))) := by
    rw [Doc.eval] at ht
    split at ht
    · exact ⟨_, _, ht, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, ht, .inr ⟨rfl, rfl⟩⟩
  obtain ⟨label, marker, hh, which⟩ := part
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hh
  obtain ⟨⟨_, _, colon, _⟩, hs, eq⟩ := Doc.eval_map_hit.mp hm
  cases eq
  obtain ⟨q, first, _, hn, h, rfl⟩ := Doc.eval_seq_hit.mp hs
  obtain ⟨r, middle, _, hq, hc, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨_, _, body, hk, hv, rfl⟩ := Doc.eval_seq_hit.mp hc
  obtain ⟨hscan, hkind, rfl, rfl⟩ := Read.normalToken_hit hk
  rw [Doc.eval_cut_hit, tupleOperand_strict strict] at hv
  refine ⟨dots, _, _, _, p, q, r, colon, head, first, middle, body, ?_, hn, ?_, hscan, hkind, hv, rfl, ?_⟩
  · cases dots with
    | none => exact (Doc.eval_opt_none.mp hd).2
    | some node =>
      obtain ⟨_, _, hnode, rfl⟩ := Doc.eval_tag_hit.mp (Doc.eval_opt_some.mp hd)
      obtain ⟨t, htok, rfl⟩ := Doc.eval_mapWithContext_hit.mp hnode
      obtain ⟨hts, htk, rfl, rfl⟩ := Read.normalToken_hit htok
      exact ⟨t, hts, htk, rfl, rfl, rfl⟩
  all_goals
    rcases which with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
    · simp [Doc.eval] at hq
      obtain ⟨rfl, rfl, rfl⟩ := hq
      first | exact ⟨rfl, rfl⟩ | simp [hl, Derivation.append]
    · obtain ⟨node, hnode, rfl⟩ := Doc.eval_map_hit.mp hq
      obtain ⟨t, htok, rfl⟩ := Doc.eval_mapWithContext_hit.mp hnode
      obtain ⟨hts, htk, rfl, rfl⟩ := Read.normalToken_hit htok
      first | exact ⟨t, hts, htk, rfl, rfl, rfl⟩ | simp [hl, Derivation.append]

theorem tupleNameAhead_hit (ahead : Doc.eval src.entry src.bytes call ctx pos tupleNameAhead = .hit () stop tr) :
    stop = pos ∧ tr = {} := by
  rw [tupleNameAhead, Doc.eval] at ahead
  split at ahead <;> grind

theorem tupleElement_named (ahead : Doc.eval src.entry src.bytes call ctx pos tupleNameAhead = .hit () stop tr) :
    Doc.eval src.entry src.bytes call ctx pos tupleElement =
      markReply .tuple_element "named" pos (cutReply pos (call .named_tuple_member ctx pos)) := by
  obtain ⟨eq, rfl⟩ := tupleNameAhead_hit ahead
  subst stop
  rw [tupleElement, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, ahead]
  cases hc : call .named_tuple_member ctx pos with
  | fail reason => cases reason <;> simp [Doc.eval, hc, choiceReply, markReply, cutReply]
  | hit => simp [Doc.eval, hc, choiceReply, markReply, cutReply, Derivation.append]

theorem tupleElement_unnamed (miss : Doc.eval src.entry src.bytes call ctx pos tupleNameAhead = .fail .miss) :
    Doc.eval src.entry src.bytes call ctx pos tupleElement =
      markReply .tuple_element "unnamed" pos (call .tuple_element_type ctx pos) := by
  rw [tupleElement, Doc.eval_choice, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, miss]
  rfl

end Spec.TypeScript.Full
