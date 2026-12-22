import Spec.TypeScript.Full.SignatureEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}

theorem methodTail_miss :
    eval src call ctx pos methodTail = .fail .miss ↔
      ∃ t, scan src pos .normal ctx.mode = .ok t ∧ ¬(t.kind = .leftParen ∨ t.kind = .less) := by
  rw [methodTail, eval_tag, ite_eq_left (by rfl), eval_map, eval_seq]
  cases hs : scan src pos .normal ctx.mode with
  | error => simp [signatureStart, eval, hs, bindReply, markReply]
  | ok t =>
    rw [signatureStart, peek_guard _ hs]
    simp only [Bool.or_eq_true, beq_iff_eq]
    by_cases hk : t.kind = .leftParen ∨ t.kind = .less
    · simp only [ite_eq_left hk, bindReply_pure, eval_cut]
      cases eval src call ctx pos (signatureTail (r := .named_signature)) with
      | fail reason => cases reason <;> simp [cutReply, bindReply, markReply] <;> exact hk.resolve_left
      | hit => simp [cutReply, bindReply, markReply]; exact hk.resolve_left
    · simp [hk, bindReply, markReply]
      exact ⟨fun h => hk (.inl h), fun h => hk (.inr h)⟩

theorem namedTail_hit {tail : NamedTail} (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (.choice methodTail propertyTail) = .hit tail stop tr) :
    ∃ t p ending last, scan src pos .normal ctx.mode = .ok t ∧
      call .type_member_terminator ctx p = .hit ending stop last ∧
      match tail with
      | .method types args result k =>
        (t.kind = .leftParen ∨ t.kind = .less) ∧ k = stop ∧ ∃ inner,
          eval src call ctx pos (signatureTail (r := .named_signature)) =
            .hit (types, args, result, k) stop inner ∧
          tr = { inner with marks := ⟨.named_signature, "method", pos, stop⟩ :: inner.marks }
      | .property ty init k =>
        ¬(t.kind = .leftParen ∨ t.kind = .less) ∧ k = stop ∧ ∃ q first middle,
          optReply pos (call .annotation ctx pos) = .hit ty q first ∧
          optReply q (call .initializer ctx q) = .hit init p middle ∧
          tr = ⟨first.tokens ++ middle.tokens ++ last.tokens,
            ⟨.named_signature, "property", pos, stop⟩ :: (first.marks ++ middle.marks ++ last.marks)⟩ := by
  rw [eval] at hit
  split at hit
  next miss =>
    obtain ⟨t, hs, hk⟩ := methodTail_miss.mp miss
    obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
    obtain ⟨⟨ty, init, _⟩, hp, rfl⟩ := eval_map_hit.mp hm
    obtain ⟨q, first, _, ht, hr, rfl⟩ := eval_seq_hit.mp hp
    obtain ⟨p, middle, last, hi, he, rfl⟩ := eval_seq_hit.mp hr
    rw [eval_opt, eval_ref] at ht hi
    obtain ⟨eq, ending, hlast⟩ := memberStop_hit strict he
    exact ⟨t, p, ending, last, hs, hlast, hk, eq, q, first, middle, ht, hi, by simp [Derivation.append]⟩
  · obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
    obtain ⟨⟨_, types, args, result, _⟩, hp, rfl⟩ := eval_map_hit.mp hm
    obtain ⟨_, _, inner, ht, hc, rfl⟩ := eval_seq_hit.mp hp
    cases hs : scan src pos .normal ctx.mode with
    | error => simp [signatureStart, eval, hs] at ht
    | ok t =>
      rw [signatureStart, peek_guard _ hs] at ht
      split at ht
      next hk =>
        cases ht
        have parsed := eval_cut_hit.mp hc
        obtain ⟨eq, ending, _, _, _, _, p, _, _, _, last, _, _, _, _, _, _, _, hlast, _⟩ :=
          signatureTail_hit strict parsed
        exact ⟨_, p, ending, last, rfl, hlast, by simpa using hk, eq, inner, parsed, rfl⟩
      · contradiction

theorem namedSignature_hit {value : Node}
    (hit : eval src call ctx pos namedSignature = .hit value stop tr) :
    ∃ name question tail p q first middle last,
      call .property_name ctx pos = .hit name p first ∧
      eval src call ctx p (opt signatureQuestion) = .hit question q middle ∧
      eval src call ctx q (.choice methodTail propertyTail) = .hit tail stop last ∧
      value = NamedTail.build ctx name question tail ∧
      tr = ⟨first.tokens ++ middle.tokens ++ last.tokens,
        ⟨.named_signature, "name", pos, p⟩ :: (first.marks ++ middle.marks ++ last.marks)⟩ := by
  obtain ⟨⟨name, question, tail⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨p, _, _, hn, hr, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨_, first, hc, rfl⟩ := eval_tag_hit.mp hn
  obtain ⟨q, middle, last, hq, ht, rfl⟩ := eval_seq_hit.mp hr
  exact ⟨name, question, tail, p, q, first, middle, last, hc, hq, ht, rfl, by simp [Derivation.append]⟩

end Spec.TypeScript.Full
