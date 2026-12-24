import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.TypeArgumentsEval
import Spec.TypeScript.Full.TypeOperatorEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {value : Node} {tr : Derivation}

theorem importTypeHead_hit {kw left right : Token} {arg : Node} {attrs : Option Node}
    (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos importTypeHead = .hit (kw, ⟨left, (arg, attrs), right⟩) stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok kw ∧ kw.kind = .kwImport ∧ kw.flags = .plain ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes kw.span.stop .normal = .ok left ∧ left.kind = .leftParen ∧
      ∃ p q first rest,
        call .type ctx left.span.stop = .hit arg p first ∧
        Doc.eval src.entry src.bytes call ctx p (opt (r := .import_type_body) (.ref .import_type_attributes)) =
          .hit attrs q rest ∧
        Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok right ∧ right.kind = .rightParen ∧
        stop = right.span.stop ∧
        tr = ⟨kw :: left :: (first.tokens ++ rest.tokens ++ [right]),
          ⟨.import_type_body, "parentheses", pos, stop⟩ :: (first.marks ++ rest.marks)⟩ := by
  obtain ⟨_, _, h, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨_, _, _, hk, hb, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨hs, kind, plain, rfl, rfl⟩ := typeKeyword_hit strict hk
  obtain ⟨_, q, _, _, _, hl, hi, hr, rfl⟩ := Doc.eval_delimited_hit.mp (Doc.eval_cut_hit.mp hb)
  obtain ⟨hls, hlk, rfl, rfl⟩ := requiredRight_hit hl
  rw [typeClose_strict strict] at hr
  obtain ⟨hrs, hrk, rfl, rfl⟩ := requiredRight_hit hr
  obtain ⟨p, first, rest, ht, ha, rfl⟩ := Doc.eval_seq_hit.mp hi
  exact ⟨hs, kind, plain, hls, hlk, p, q, first, rest, ht, ha, hrs, hrk, rfl,
    by simp [Derivation.append]⟩

theorem importQualifier_hit (hit : Doc.eval src.entry src.bytes call ctx pos importQualifier = .hit value stop tr) :
    ∃ dot inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok dot ∧ dot.kind = .dot ∧
      call .entity_name ctx dot.span.stop = .hit value stop inner ∧
      tr = ⟨dot :: inner.tokens, ⟨.import_type_body, "qualifier", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨dot, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hm
  obtain ⟨_, _, _, hd, hn, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit hd
  obtain ⟨⟨_, _⟩, ha, rfl⟩ := Doc.eval_map_hit.mp (Doc.eval_cut_hit.mp hn)
  obtain ⟨_, _, inner, hv, hc, rfl⟩ := Doc.eval_seq_hit.mp ha
  obtain ⟨_, rfl, rfl⟩ := Doc.peek_hit_iff.mp (Doc.eval_validate_hit.mp hv).1
  exact ⟨dot, inner, hs, hk, Doc.eval_cut_hit.mp hc, rfl⟩

theorem importTypeBody_hit (hit : Doc.eval src.entry src.bytes call ctx pos importTypeBody = .hit value stop tr) :
    ∃ kw left arg attrs right p q name args first middle last,
      Doc.eval src.entry src.bytes call ctx pos importTypeHead = .hit (kw, ⟨left, (arg, attrs), right⟩) p first ∧
      Doc.eval src.entry src.bytes call ctx p (opt importQualifier) = .hit name q middle ∧
      Doc.eval src.entry src.bytes call ctx q (opt (attachedTypeArguments (r := .import_type_body)
        ⟨"arguments", by decide⟩)) = .hit args stop last ∧
      value = Node.imported ctx ⟨kw.span.start, stop⟩ arg attrs name args ∧
      tr = first.append (middle.append last) := by
  obtain ⟨⟨⟨kw, ⟨left, ⟨arg, attrs⟩, right⟩⟩, name, args, _⟩, hp, rfl⟩ :=
    Doc.eval_mapWithContext_hit.mp hit
  obtain ⟨p, first, _, hh, ht, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨q, middle, _, hn, hg, rfl⟩ := Doc.eval_seq_hit.mp ht
  obtain ⟨_, last, _, ha, he, rfl⟩ := Doc.eval_seq_hit.mp hg
  rw [Doc.eval_here] at he
  cases he
  exact ⟨kw, left, arg, attrs, right, p, q, name, args, first, middle, last, hh, hn, ha, rfl,
    by simp [Derivation.append]⟩

theorem Node.typeOfImport_imported (start : Nat) (span : Span) (arg : Node)
    (attrs name : Option Node) (args : Option Delimited) :
    Node.typeOfImport start (Node.imported ctx span arg attrs name args) =
      Node.inContext ctx ⟨start, span.stop⟩ .importType (.child arg (.optional attrs (.optional name
        (.optionalMany (args.map Delimited.items) (.flag true .nil))))) := rfl

end Spec.TypeScript.Full
