import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.SignatureEval
import Spec.TypeScript.Full.TypeArgumentsEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}

theorem indexParameters_hit {args : Delimited} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos indexParameters = .hit args stop tr) :
    args.span.stop = stop ∧ ∃ left right inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .leftBracket ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes args.items.span.stop .normal = .ok right ∧ right.kind = .rightBracket ∧
      args.span = ⟨left.span.start, right.span.stop⟩ ∧ args.items.span.start = left.span.stop ∧
      Doc.eval src.entry src.bytes call (ctx.enter .indexParameters) left.span.stop
        (.commaItems (r := .index_parameters) (.ref .parameter) true true) =
        .hit args.items args.items.span.stop inner ∧
      tr = ⟨left :: (inner.tokens ++ [right]), ⟨.index_parameters, "brackets", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, h, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨e, he, rfl⟩ := Doc.eval_map_hit.mp h
  obtain ⟨_, _, _, inner, _, hl, hi, hr, rfl⟩ := Doc.eval_delimited_hit.mp he
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit hl
  rw [typeClose_strict strict] at hr
  obtain ⟨ht, hu, rfl, rfl⟩ := requiredRight_hit hr
  rw [Doc.eval_within] at hi
  have hm := (Doc.commaItems_span hi).1
  exact ⟨rfl, e.left, e.right, inner, hs, hk, by simpa [hm] using ht, hu, rfl, congrArg Span.start hm,
    by simpa [hm] using hi, by simp [Derivation.append]⟩

theorem indexAhead_hit (hit : Doc.eval src.entry src.bytes call ctx pos indexAhead = .hit () stop tr) :
    stop = pos ∧ tr = {} := by
  rw [indexAhead, Doc.eval] at hit
  split at hit
  · contradiction
  · cases hit; exact ⟨rfl, rfl⟩

theorem indexSignature_hit {value : Node} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos indexSignature = .hit value stop tr) :
    Doc.eval src.entry src.bytes call ctx pos indexAhead = .hit () pos {} ∧
    ∃ params ty ending p q first middle last,
      call .index_parameters ctx pos = .hit params p first ∧
      optReply p (call .annotation ctx p) = .hit ty q middle ∧
      call .type_member_terminator ctx q = .hit ending stop last ∧
      value = Node.indexSignature ctx params ty stop ∧
      value.span = ⟨params.span.start, stop⟩ ∧ value.flags = .ofContext ctx ∧
      tr = ⟨first.tokens ++ middle.tokens ++ last.tokens,
        ⟨.index_signature, "brackets", pos, stop⟩ :: (first.marks ++ middle.marks ++ last.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨⟨⟩, params, ty, _⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, ha, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨rfl, rfl⟩ := indexAhead_hit ha
  obtain ⟨p, first, _, hparams, ht, rfl⟩ := Doc.eval_seq_hit.mp (Doc.eval_cut_hit.mp hc)
  obtain ⟨q, middle, last, hty, he, rfl⟩ := Doc.eval_seq_hit.mp ht
  rw [Doc.eval_opt, Doc.eval_ref] at hty
  obtain ⟨rfl, ending, hlast⟩ := memberStop_hit strict he
  exact ⟨ha, params, ty, ending, p, q, first, middle, last, hparams, hty, hlast,
    rfl, rfl, rfl, by simp [Derivation.append]⟩

end Spec.TypeScript.Full
