import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeArgumentsEval

namespace Spec.TypeScript.Full

open Initial

theorem Node.tupleOptional_some {n result : Node} :
    n.tupleOptional = some result ↔ ∃ span inner flags,
      n = .mk span .jSDocNullableType (.child inner (.flag true .nil)) flags ∧
      result = .mk span .optionalType (.child inner .nil) flags := by
  constructor
  · intro h
    obtain ⟨span, kind, fields, flags⟩ := n
    cases kind with
    | jSDocNullableType =>
      cases fields with
      | child inner rest =>
        cases rest with
        | flag suffix tail =>
          cases tail
          cases suffix
          · contradiction
          · cases h
            exact ⟨_, _, _, rfl, rfl⟩
    | _ => contradiction
  · rintro ⟨_, _, _, rfl, rfl⟩
    rfl

theorem Node.tupleOptional_unchanged (n : Node)
    (other : ∀ span inner flags,
      n ≠ .mk span .jSDocNullableType (.child inner (.flag true .nil)) flags) :
    n.tupleOptional.getD n = n := by
  cases h : n.tupleOptional with
  | none => rfl
  | some result =>
    obtain ⟨span, inner, flags, eq, _⟩ := tupleOptional_some.mp h
    exact (other span inner flags eq).elim

theorem Node.tupleOptional_preserves (n : Node) :
    let result := n.tupleOptional.getD n
    result.span = n.span ∧ result.flags = n.flags ∧ result.children = n.children := by
  dsimp only
  cases h : n.tupleOptional with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some result =>
    obtain ⟨_, _, _, rfl, rfl⟩ := tupleOptional_some.mp h
    exact ⟨rfl, rfl, rfl⟩

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {value : Node}

theorem optionalType_result {next : Token} (parsed : call .type ctx pos = .hit value stop tr)
    (follow : scan src stop .normal ctx.mode = .ok next) :
    eval src call ctx pos optionalType = .hit (value.tupleOptional.getD value) stop
      ⟨tr.tokens, ⟨.optional_type, "type", pos, stop⟩ :: (tr.marks ++
        if value.tupleOptional.isSome then [⟨.optional_type, "question", stop, stop⟩] else [])⟩ := by
  rw [optionalType, eval, eval, eval_tag, ite_eq_left (by rfl), eval_ref, parsed]
  have active : enabled .optional_type ⟨"question", by decide⟩ ctx = true := rfl
  cases h : value.tupleOptional <;> simp [eval, markReply, h, follow, active, Derivation.append]

theorem tupleOperand_strict {src : Read.Input} {r : Rule} {actual : Body r Node} (strict : ctx.flags.typeProbe = false) :
    Doc.eval src.entry src.bytes call ctx pos (tupleOperand actual) = Doc.eval src.entry src.bytes call ctx pos actual := by
  simp [tupleOperand, missingTypeAt, Doc.eval, strict]

theorem tupleItem_single {src : Read.Input} {nodes : List Node} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos tupleItem = .hit nodes stop tr) :
    ∃ node, nodes = [node] ∧ call .tuple_element ctx pos = .hit node stop tr := by
  dsimp only [tupleItem] at hit
  obtain ⟨⟨node, rest⟩, h, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨q, first, last, hitem, hmore, rfl⟩ := Doc.eval_seq_hit.mp h
  simp [gather, Doc.eval, strict] at hmore
  obtain ⟨rfl, rfl, rfl⟩ := hmore
  rw [Doc.eval_choice] at hitem
  have miss : Doc.eval src.entry src.bytes call ctx pos (missingTypeArgument (r := .tuple_type)) = .fail .miss := by
    simp [missingTypeArgument, missingTypeAt, Doc.eval, strict]
  rw [miss, choiceReply] at hitem
  obtain ⟨⟨_, n⟩, hentry, rfl⟩ := Doc.eval_map_hit.mp hitem
  obtain ⟨p, lead, body, ha, hc, rfl⟩ := Doc.eval_seq_hit.mp hentry
  refine ⟨_, rfl, ?_⟩
  suffices p = pos ∧ lead = {} by
    obtain ⟨rfl, rfl⟩ := this
    simpa [Doc.eval_ref, Derivation.append] using hc
  rw [typeStart, Doc.eval_choice] at ha
  cases hg : Doc.eval src.entry src.bytes call ctx pos (groupedTypeStart (r := .tuple_type)) with
  | hit => simp [hg, choiceReply] at ha; grind [groupedTypeStart_hit]
  | fail reason =>
    cases reason <;> simp [hg, choiceReply] at ha
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => simp [Doc.eval, hs] at ha
    | ok t =>
      simp [Doc.eval, hs, signedTypeStart, tok] at ha
      split at ha <;> grind

theorem restType_hit {src : Read.Input} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos restType = .hit value stop tr) :
    ∃ t inner body, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .ellipsis ∧
      call .type ctx t.span.stop = .hit inner stop body ∧
      value = Node.inContext ctx ⟨t.span.start, inner.span.stop⟩ .restType (.child inner .nil) ∧
      tr = ⟨t :: body.tokens, ⟨.rest_type, "dots", pos, stop⟩ :: body.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨t, inner⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, body, ht, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit ht
  rw [Doc.eval_cut_hit, tupleOperand_strict strict] at hc
  exact ⟨t, inner, body, hs, hk, hc, rfl, rfl⟩

end Spec.TypeScript.Full
