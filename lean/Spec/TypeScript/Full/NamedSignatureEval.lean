import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.SignatureEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}

theorem methodTail_miss :
    Doc.eval src.entry src.bytes call ctx pos methodTail = .fail .miss ↔
      ∃ t, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ ¬(t.kind = .leftParen ∨ t.kind = .less) := by
  rw [methodTail, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval_map, Doc.eval_seq]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [signatureStart, Doc.eval, hs, bindReply, markReply]
  | ok t =>
    rw [signatureStart, Doc.peek_guard _ hs]
    simp only [Bool.or_eq_true, beq_iff_eq]
    by_cases hk : t.kind = .leftParen ∨ t.kind = .less
    · simp only [ite_eq_left hk, bindReply_pure, Doc.eval_cut]
      cases Doc.eval src.entry src.bytes call ctx pos (signatureTail (r := .named_signature)) with
      | fail reason => cases reason <;> simp [cutReply, bindReply, markReply] <;> exact hk.resolve_left
      | hit => simp [cutReply, bindReply, markReply]; exact hk.resolve_left
    · simp [hk, bindReply, markReply]
      exact ⟨fun h => hk (.inl h), fun h => hk (.inr h)⟩

theorem namedTail_hit {tail : NamedTail} (strict : ctx.flags.typeProbe = false)
    (hit : Doc.eval src.entry src.bytes call ctx pos (.choice methodTail propertyTail) = .hit tail stop tr) :
    ∃ t p ending last, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧
      call .type_member_terminator ctx p = .hit ending stop last ∧
      match tail with
      | .method types args result k =>
        (t.kind = .leftParen ∨ t.kind = .less) ∧ k = stop ∧ ∃ inner,
          Doc.eval src.entry src.bytes call ctx pos (signatureTail (r := .named_signature)) =
            .hit (types, args, result, k) stop inner ∧
          tr = { inner with marks := ⟨.named_signature, "method", pos, stop⟩ :: inner.marks }
      | .property ty init k =>
        ¬(t.kind = .leftParen ∨ t.kind = .less) ∧ k = stop ∧ ∃ q first middle,
          optReply pos (call .annotation ctx pos) = .hit ty q first ∧
          optReply q (call .initializer ctx q) = .hit init p middle ∧
          tr = ⟨first.tokens ++ middle.tokens ++ last.tokens,
            ⟨.named_signature, "property", pos, stop⟩ :: (first.marks ++ middle.marks ++ last.marks)⟩ := by
  rw [Doc.eval] at hit
  split at hit
  next miss =>
    obtain ⟨t, hs, hk⟩ := methodTail_miss.mp miss
    obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
    obtain ⟨⟨ty, init, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hm
    obtain ⟨q, first, _, ht, hr, rfl⟩ := Doc.eval_seq_hit.mp hp
    obtain ⟨p, middle, last, hi, he, rfl⟩ := Doc.eval_seq_hit.mp hr
    rw [Doc.eval_opt, Doc.eval_ref] at ht hi
    obtain ⟨eq, ending, hlast⟩ := memberStop_hit strict he
    exact ⟨t, p, ending, last, hs, hlast, hk, eq, q, first, middle, ht, hi, by simp [Derivation.append]⟩
  · obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
    obtain ⟨⟨_, types, args, result, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp hm
    obtain ⟨_, _, inner, ht, hc, rfl⟩ := Doc.eval_seq_hit.mp hp
    cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
    | error => simp [signatureStart, Doc.eval, hs] at ht
    | ok t =>
      rw [signatureStart, Doc.peek_guard _ hs] at ht
      split at ht
      next hk =>
        cases ht
        have parsed := Doc.eval_cut_hit.mp hc
        obtain ⟨eq, ending, _, _, _, _, p, _, _, _, last, _, _, _, _, _, _, _, hlast, _⟩ :=
          signatureTail_hit strict parsed
        exact ⟨_, p, ending, last, rfl, hlast, by simpa using hk, eq, inner, parsed, rfl⟩
      · contradiction

theorem namedSignature_hit {value : Node}
    (hit : Doc.eval src.entry src.bytes call ctx pos namedSignature = .hit value stop tr) :
    ∃ name question tail p q first middle last,
      call .property_name ctx pos = .hit name p first ∧
      Doc.eval src.entry src.bytes call ctx p (opt signatureQuestion) = .hit question q middle ∧
      Doc.eval src.entry src.bytes call ctx q (.choice methodTail propertyTail) = .hit tail stop last ∧
      value = NamedTail.build ctx name question tail ∧
      tr = ⟨first.tokens ++ middle.tokens ++ last.tokens,
        ⟨.named_signature, "name", pos, p⟩ :: (first.marks ++ middle.marks ++ last.marks)⟩ := by
  obtain ⟨⟨name, question, tail⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hit
  obtain ⟨p, _, _, hn, hr, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨_, first, hc, rfl⟩ := Doc.eval_tag_hit.mp hn
  obtain ⟨q, middle, last, hq, ht, rfl⟩ := Doc.eval_seq_hit.mp hr
  exact ⟨name, question, tail, p, q, first, middle, last, hc, hq, ht, rfl, by simp [Derivation.append]⟩

end Spec.TypeScript.Full
