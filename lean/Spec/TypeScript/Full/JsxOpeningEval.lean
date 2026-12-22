import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.Rules.JsxOpening

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}

theorem jsxStart_hit {r : Rule} {kind : TokenKind} {t : Token}
    (hit : eval (owner := r) src call ctx pos (jsxStart kind) = .hit t stop tr) :
    scan src pos ctx.flags.jsxEntry.goal ctx.mode = .ok t ∧ t.kind = kind ∧
      stop = t.span.stop ∧ tr = { tokens := [t] } := by
  rw [eval_jsxStart, eval] at hit
  split at hit <;> grind

theorem jsxOpeningHead_hit {l : Token} {name attrs : Node} {types : Option Delimited}
    (hit : eval src call ctx pos jsxOpeningHead = .hit (l, name, types, attrs) stop tr) :
    scan src pos ctx.flags.jsxEntry.goal ctx.mode = .ok l ∧ l.kind = .less ∧
    ∃ q u tn tt ta, call .jsx_tag_name ctx l.span.stop = .hit name q tn ∧
      (match types with
       | none => u = q ∧ tt = {}
       | some args => call .type_arguments ctx q = .hit args u tt) ∧
      call .jsx_attributes ctx u = .hit attrs stop ta ∧
      tr = ⟨l :: (tn.tokens ++ tt.tokens ++ ta.tokens),
        ⟨.jsx_opening_element, "head", pos, stop⟩ :: (tn.marks ++ tt.marks ++ ta.marks)⟩ := by
  obtain ⟨_, _, h, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨_, _, _, hl, rest, rfl⟩ := eval_seq_hit.mp h
  obtain ⟨hs, hk, rfl, rfl⟩ := jsxStart_hit hl
  obtain ⟨q, tn, _, hn, tail, rfl⟩ := eval_seq_hit.mp rest
  obtain ⟨u, tt, ta, ht, ha, rfl⟩ := eval_seq_hit.mp tail
  refine ⟨hs, hk, q, u, tn, tt, ta, hn, ?_, ha, by simp [Derivation.append]⟩
  cases types with
  | none => exact (eval_opt_none.mp ht).2
  | some args =>
    obtain ⟨⟨_, _⟩, hp, rfl⟩ := eval_map_hit.mp (eval_opt_some.mp ht)
    obtain ⟨p, front, _, look, parsed, rfl⟩ := eval_seq_hit.mp hp
    obtain ⟨rfl, rfl⟩ : p = q ∧ front = {} := by
      rw [nextKind, eval, eval] at look
      split at look <;> grind
    exact parsed

theorem jsxGreater_hit {r : Rule} {t : Token}
    (hit : eval (owner := r) src call ctx pos (.tok .jsxTag .greater) = .hit t stop tr) :
    scan src pos .jsxTag ctx.mode = .ok t ∧ t.kind = .greater ∧ stop = t.span.stop ∧
      tr = { tokens := [t] } := by
  rw [eval] at hit
  split at hit <;> grind

theorem jsxRight_hit {r : Rule} {t : Token}
    (hit : eval (owner := r) src call ctx pos jsxRight = .hit t stop tr) :
    scan src pos .jsxTag ctx.mode = .ok t ∧ t.kind = .greater ∧ stop = t.span.stop ∧
      tr = { tokens := [t] } := by
  obtain ⟨⟨_, _⟩, h, rfl⟩ := eval_map_hit.mp hit
  obtain ⟨_, _, _, hv, ht, rfl⟩ := eval_seq_hit.mp h
  obtain ⟨_, rfl, rfl⟩ := peek_hit_iff.mp (eval_validate_hit.mp hv).1
  exact jsxGreater_hit ht

theorem jsxOpeningEnd_hit {selfClosing : Bool} {r : Token}
    (hit : eval src call ctx pos jsxOpeningEnd = .hit (selfClosing, r) stop tr) :
    stop = r.span.stop ∧ r.kind = .greater ∧
      if selfClosing then ∃ slash, scan src pos .normal ctx.mode = .ok slash ∧ slash.kind = .slash ∧
        scan src slash.span.stop .jsxTag ctx.mode = .ok r ∧ tr.tokens = [slash, r]
      else scan src pos .jsxTag ctx.mode = .ok r ∧ tr.tokens = [r] := by
  rw [jsxOpeningEnd, eval] at hit
  split at hit
  · obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
    obtain ⟨⟨slash, last⟩, hp, eq⟩ := eval_map_hit.mp hm
    cases eq
    obtain ⟨_, _, _, hs, hr, rfl⟩ := eval_seq_hit.mp hp
    obtain ⟨first, hk, rfl, rfl⟩ := requiredRight_hit hs
    obtain ⟨second, hg, rfl, rfl⟩ := jsxRight_hit hr
    exact ⟨rfl, hg, slash, first, hk, second, rfl⟩
  · obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
    obtain ⟨_, hr, eq⟩ := eval_map_hit.mp hm
    cases eq
    obtain ⟨hs, hk, rfl, rfl⟩ := jsxGreater_hit hr
    exact ⟨rfl, hk, hs, rfl⟩

theorem jsxOpeningElement_hit {n : Node}
    (hit : eval src call ctx pos jsxOpeningElement = .hit n stop tr) :
    ∃ l name types attrs q front selfClosing r last,
      eval src call ctx pos jsxOpeningHead = .hit (l, name, types, attrs) q front ∧
      eval src call ctx q jsxOpeningEnd = .hit (selfClosing, r) stop last ∧
      stop = r.span.stop ∧ n.span = ⟨l.span.start, stop⟩ ∧
      n.kind = (if selfClosing then .jsxSelfClosingElement else .jsxOpeningElement) ∧
      n.children = name :: ((types.map Delimited.items).toList.flatMap Items.values ++ [attrs]) ∧
      tr = front.append last := by
  obtain ⟨⟨⟨l, name, types, attrs⟩, sc, r⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨q, front, last, hh, he, rfl⟩ := eval_seq_hit.mp hp
  have hr := eval_cut_hit.mp he
  obtain ⟨rfl, _⟩ := jsxOpeningEnd_hit hr
  refine ⟨l, name, types, attrs, q, front, sc, r, last, hh, hr, rfl, ?_⟩
  cases sc <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem jsxTypeClose_split (h : punctuator src pos .tsx = some (.rightShift, stop)) :
    contextualPunctuator src pos .typeDelimiter .tsx = some (.greater, pos + 1) := by
  rw [contextualPunctuator, h]
  rfl

end Spec.TypeScript.Full
