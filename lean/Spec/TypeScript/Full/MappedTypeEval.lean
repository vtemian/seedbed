import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.MappedPartsEval
import Spec.TypeScript.Full.TypeLiteralEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}

def Node.mappedParts : Node →
    Option (Option Node × Node × Option Node × Option Node × Option Node × Items Node)
  | .mk _ .mappedType fields _ =>
    let .optional ro (.child param (.optional name (.optional question (.optional ty (.many members _))))) :=
      fields
    some (ro, param, name, question, ty, members)
  | _ => none

theorem mappedOpen_hit {t : Token} (hit : Doc.eval src.entry src.bytes call ctx pos mappedOpen = .hit t stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = .leftBrace ∧
      stop = t.span.stop ∧ tr = { tokens := [t] } := by
  obtain ⟨⟨⟨⟩, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, ha, ht, rfl⟩ := Doc.eval_seq_hit.mp hp
  rw [mappedAhead, Doc.eval] at ha
  split at ha
  · contradiction
  · cases ha; exact Read.normalToken_hit ht

theorem mappedBinder_hit {binder : Enclosed (Node × Option Node)} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos mappedBinder = .hit binder stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok binder.left ∧ binder.left.kind = .leftBracket ∧
      ∃ p q first last,
        call .mapped_type_parameter ctx binder.left.span.stop = .hit binder.value.1 p first ∧
        optReply p (call .remap ctx p) = .hit binder.value.2 q last ∧
        Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok binder.right ∧ binder.right.kind = .rightBracket ∧
        stop = binder.right.span.stop ∧
        tr = ⟨binder.left :: (first.tokens ++ last.tokens ++ [binder.right]), first.marks ++ last.marks⟩ := by
  obtain ⟨_, q, _, _, _, hl, hi, hr, rfl⟩ := Doc.eval_delimited_hit.mp hit
  obtain ⟨hs, hk, rfl, rfl⟩ := requiredRight_hit hl
  rw [typeClose_strict strict] at hr
  obtain ⟨ht, hu, rfl, rfl⟩ := requiredRight_hit hr
  obtain ⟨p, first, last, hp, hn, rfl⟩ :=
    (Doc.eval_seq_hit (x := binder.value.1) (y := binder.value.2)).mp hi
  rw [Doc.eval_opt, Doc.eval_ref] at hn
  exact ⟨hs, hk, p, q, first, last, hp, hn, ht, hu, rfl, by simp [Derivation.append]⟩

theorem mappedType_hit {value : Node} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos mappedType = .hit value stop tr) :
    ∃ left ro binder question ty ending members right p q s u v w front key marker ann sep extra,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .leftBrace ∧
      optReply left.span.stop (call .readonly_modifier ctx left.span.stop) = .hit ro p front ∧
      Doc.eval src.entry src.bytes call ctx p mappedBinder = .hit binder q key ∧
      optReply q (call .optional_modifier ctx q) = .hit question s marker ∧
      optReply s (call .annotation ctx s) = .hit ty u ann ∧
      call .terminator ctx u = .hit ending v sep ∧
      call .type_member_list ctx v = .hit members w extra ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes w .normal = .ok right ∧ right.kind = .rightBrace ∧ stop = right.span.stop ∧
      value = Node.mapped ctx ⟨left.span.start, stop⟩ ro binder.value.1 binder.value.2 question ty members ∧
      value.mappedParts = some (ro, binder.value.1, binder.value.2, question, ty, members) ∧
      let body := front.append (key.append (marker.append (ann.append (sep.append extra))))
      tr = ⟨left :: (body.tokens ++ [right]), ⟨.mapped_type, "braces", pos, stop⟩ :: body.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨left, ⟨ro, binder, question, ty, _, members⟩, right⟩, he, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨_, w, _, _, _, hl, hb, hr, rfl⟩ := Doc.eval_delimited_hit.mp he
  obtain ⟨hs, hk, rfl, rfl⟩ := mappedOpen_hit hl
  rw [typeClose_strict strict] at hr
  obtain ⟨ht, hu, rfl, rfl⟩ := requiredRight_hit hr
  obtain ⟨p, front, _, hro, h1, rfl⟩ := Doc.eval_seq_hit.mp hb
  obtain ⟨q, key, _, hkey, h2, rfl⟩ := Doc.eval_seq_hit.mp h1
  obtain ⟨s, marker, _, hq, h3, rfl⟩ := Doc.eval_seq_hit.mp h2
  obtain ⟨u, ann, _, ha, h4, rfl⟩ := Doc.eval_seq_hit.mp h3
  obtain ⟨v, sep, extra, hend, hmembers, rfl⟩ := Doc.eval_seq_hit.mp h4
  rw [Doc.eval_opt, Doc.eval_ref] at hro hq ha
  obtain ⟨_, ending, hsep⟩ := checkedStop_hit strict hend
  exact ⟨left, ro, binder, question, ty, ending, members, right, p, q, s, u, v, w,
    front, key, marker, ann, sep, extra, hs, hk, hro, hkey, hq, ha, hsep, hmembers, ht, hu,
    rfl, rfl, rfl, by simp [Derivation.append]⟩

end Spec.TypeScript.Full
