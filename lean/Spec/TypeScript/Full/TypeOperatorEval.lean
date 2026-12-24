import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeSeriesEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem missingTypeName_strict (strict : ctx.flags.typeProbe = false) :
    eval src call ctx pos missingTypeName = .fail .miss := by
  simp [missingTypeName, missingTypeAt, eval, strict]

theorem typeKeyword_hit {src : Read.Input} {r : Rule} {op : TokenKind} {t : Token}
    (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (typeKeyword (r := r) op) = .hit t stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = op ∧ t.flags = .plain ∧
      stop = t.span.stop ∧ tr = { tokens := [t] } := by
  obtain ⟨ht, hi⟩ := Doc.eval_validate_hit.mp hit
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit ht
  refine ⟨hs, hk, ?_, rfl, rfl⟩
  cases he : t.flags with
  | mk fixed braced =>
    cases fixed <;> cases braced <;> simp [he, strict] at hi <;> rfl

theorem typePrefix_hit {src : Read.Input} {label : Alternative .type_operator} {op : TokenKind}
    {h : op ∈ [TokenKind.kwKeyof, .kwUnique, .kwReadonly]} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (typePrefix label op h) = .hit value stop tr) :
    ∃ t operand inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = op ∧ t.flags = .plain ∧
      call .type_operator ctx t.span.stop = .hit operand stop inner ∧
      value = Node.inContext ctx ⟨t.span.start, operand.span.stop⟩ .typeOperator
        (.token op h (.child operand .nil)) ∧
      tr = ⟨t :: inner.tokens, ⟨.type_operator, label.val, pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨t, operand⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, inner, ht, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, he, rfl, rfl⟩ := typeKeyword_hit strict ht
  rw [Doc.eval_cut_hit, Doc.eval_choice, missingConstituent_strict strict] at hc
  exact ⟨t, operand, inner, hs, hk, he, hc, rfl, rfl⟩

private theorem typeOperator_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos typeOperator = .hit value stop tr) :
    (∃ label op h, Doc.eval src.entry src.bytes call ctx pos (typePrefix label op h) = .hit value stop tr) ∨
      (∃ inner, call .infer_type ctx pos = .hit value stop inner ∧
        tr = { inner with marks := ⟨.type_operator, "infer", pos, stop⟩ :: inner.marks }) ∨
      ∃ inner, call .infer_type ctx pos = .fail .miss ∧
        call .postfix_type (ctx.enter .conditionalArm) pos = .hit value stop inner ∧
        tr = { inner with marks := ⟨.type_operator, "postfix", pos, stop⟩ :: inner.marks } := by
  unfold typeOperator at hit
  iterate 3
    rw [Doc.eval] at hit
    split at hit <;> try exact .inl ⟨_, _, _, hit⟩
  rw [Doc.eval] at hit
  split at hit
  next miss =>
    obtain ⟨_, inner, hc, rfl⟩ := Doc.eval_tag_hit.mp hit
    refine .inr (.inr ⟨inner, ?_, hc, rfl⟩)
    rw [Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_ref] at miss
    cases hi : call .infer_type ctx pos <;> simp [hi, markReply] at miss
    rw [miss]
  · obtain ⟨_, inner, hc, rfl⟩ := Doc.eval_tag_hit.mp hit
    exact .inr (.inl ⟨inner, hc, rfl⟩)

abbrev TypeOperatorToken := { t : Token //
  t.kind ∈ [TokenKind.kwKeyof, .kwUnique, .kwReadonly] ∧ t.flags = .plain }

def TypeOperatorToken.wrap (ctx : Context) (op : TypeOperatorToken) (operand : Node) : Node :=
  Node.inContext ctx ⟨op.val.span.start, operand.span.stop⟩ .typeOperator
    (.token op.val.kind op.property.1 (.child operand .nil))

theorem typeOperator_foldr {src : Read.Input} {d : Nat} (strict : ctx.flags.typeProbe = false)
    (hit : Read.run grammar src d .type_operator ctx pos = .hit value stop tr) :
    ∃ ops : List TypeOperatorToken, ∃ q n base inner,
      (Read.run grammar src n .infer_type ctx q = .hit base stop inner ∨
        Read.run grammar src n .infer_type ctx q = .fail .miss ∧
        Read.run grammar src n .postfix_type (ctx.enter .conditionalArm) q = .hit base stop inner) ∧
      d = n + 1 + ops.length ∧ tr.tokens = ops.map Subtype.val ++ inner.tokens ∧
      value = ops.foldr (TypeOperatorToken.wrap ctx) base := by
  induction d generalizing pos value tr with
  | zero => cases hit
  | succ d ih =>
    change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos typeOperator = _ at hit
    rcases typeOperator_hit hit with ⟨label, op, valid, hp⟩ | ⟨inner, hi, rfl⟩ | ⟨inner, hm, hb, rfl⟩
    · obtain ⟨t, operand, _, _, rfl, plain, hc, rfl, rfl⟩ := typePrefix_hit strict hp
      obtain ⟨ops, q, n, base, inner, hb, hd, ht, hv⟩ := ih hc
      refine ⟨⟨t, valid, plain⟩ :: ops, q, n, base, inner, hb, ?_, ?_, ?_⟩
      · rw [List.length_cons, hd, Nat.add_assoc]
      · simp [ht]
      · rw [hv]; rfl
    · exact ⟨[], pos, d, value, inner, .inl hi, rfl, rfl, rfl⟩
    · exact ⟨[], pos, d, value, inner, .inr ⟨hm, hb⟩, rfl, rfl, rfl⟩

end Spec.TypeScript.Full
