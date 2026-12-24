import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadJsxEntry
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.Rules.JsxOpening

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}

theorem jsxStart_hit {src : Read.Input} {r : Rule} {kind : TokenKind} {t : Token}
    (hit : Doc.eval (owner := r) src.entry src.bytes call ctx pos (jsxStart kind) = .hit t stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos ctx.flags.jsxEntry.goal = .ok t ∧ t.kind = kind ∧
      stop = t.span.stop ∧ tr = { tokens := [t] } := by
  rw [Read.eval_jsxStart (src := src), Doc.eval] at hit
  split at hit <;> grind

theorem jsxOpeningHead_hit {src : Read.Input} {l : Token} {name attrs : Node} {types : Option Delimited}
    (hit : Doc.eval src.entry src.bytes call ctx pos jsxOpeningHead = .hit (l, name, types, attrs) stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos ctx.flags.jsxEntry.goal = .ok l ∧ l.kind = .less ∧
    ∃ q u tn tt ta, call .jsx_tag_name ctx l.span.stop = .hit name q tn ∧
      (match types with
       | none => u = q ∧ tt = {}
       | some args => call .type_arguments ctx q = .hit args u tt) ∧
      call .jsx_attributes ctx u = .hit attrs stop ta ∧
      tr = ⟨l :: (tn.tokens ++ tt.tokens ++ ta.tokens),
        ⟨.jsx_opening_element, "head", pos, stop⟩ :: (tn.marks ++ tt.marks ++ ta.marks)⟩ := by
  obtain ⟨_, _, h, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨_, _, _, hl, rest, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨hs, hk, rfl, rfl⟩ := jsxStart_hit hl
  obtain ⟨q, tn, _, hn, tail, rfl⟩ := Doc.eval_seq_hit.mp rest
  obtain ⟨u, tt, ta, ht, ha, rfl⟩ := Doc.eval_seq_hit.mp tail
  refine ⟨hs, hk, q, u, tn, tt, ta, hn, ?_, ha, by simp [Derivation.append]⟩
  cases types with
  | none => exact (Doc.eval_opt_none.mp ht).2
  | some args =>
    obtain ⟨⟨_, _⟩, hp, rfl⟩ := Doc.eval_map_hit.mp (Doc.eval_opt_some.mp ht)
    obtain ⟨p, front, _, look, parsed, rfl⟩ := Doc.eval_seq_hit.mp hp
    obtain ⟨rfl, rfl⟩ : p = q ∧ front = {} := by
      rw [nextKind, Doc.eval, Doc.eval] at look
      split at look <;> grind
    exact parsed

theorem jsxGreater_hit {src : Read.Input} {r : Rule} {t : Token}
    (hit : Doc.eval (owner := r) src.entry src.bytes call ctx pos (.tok .jsxTag .greater) = .hit t stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag = .ok t ∧ t.kind = .greater ∧ stop = t.span.stop ∧
      tr = { tokens := [t] } := by
  rw [Doc.eval] at hit
  split at hit <;> grind

theorem jsxRight_hit {src : Read.Input} {r : Rule} {t : Token}
    (hit : Doc.eval (owner := r) src.entry src.bytes call ctx pos jsxRight = .hit t stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag = .ok t ∧ t.kind = .greater ∧ stop = t.span.stop ∧
      tr = { tokens := [t] } := by
  obtain ⟨⟨_, _⟩, h, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hv, ht, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨_, rfl, rfl⟩ := Doc.peek_hit_iff.mp (Doc.eval_validate_hit.mp hv).1
  exact jsxGreater_hit ht

theorem jsxOpeningEnd_hit {src : Read.Input} {selfClosing : Bool} {r : Token}
    (hit : Doc.eval src.entry src.bytes call ctx pos jsxOpeningEnd = .hit (selfClosing, r) stop tr) :
    stop = r.span.stop ∧ r.kind = .greater ∧
      if selfClosing then ∃ slash, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok slash ∧ slash.kind = .slash ∧
        Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes slash.span.stop .jsxTag = .ok r ∧ tr.tokens = [slash, r]
      else Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag = .ok r ∧ tr.tokens = [r] := by
  rw [jsxOpeningEnd, Doc.eval] at hit
  split at hit
  · obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
    obtain ⟨⟨slash, last⟩, hp, eq⟩ := Doc.eval_map_hit.mp hm
    cases eq
    obtain ⟨_, _, _, hs, hr, rfl⟩ := Doc.eval_seq_hit.mp hp
    obtain ⟨first, hk, rfl, rfl⟩ := requiredRight_hit hs
    obtain ⟨second, hg, rfl, rfl⟩ := jsxRight_hit hr
    exact ⟨rfl, hg, slash, first, hk, second, rfl⟩
  · obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
    obtain ⟨_, hr, eq⟩ := Doc.eval_map_hit.mp hm
    cases eq
    obtain ⟨hs, hk, rfl, rfl⟩ := jsxGreater_hit hr
    exact ⟨rfl, hk, hs, rfl⟩

theorem jsxOpeningElement_hit {src : Read.Input} {n : Node}
    (hit : Doc.eval src.entry src.bytes call ctx pos jsxOpeningElement = .hit n stop tr) :
    ∃ l name types attrs q front selfClosing r last,
      Doc.eval src.entry src.bytes call ctx pos jsxOpeningHead = .hit (l, name, types, attrs) q front ∧
      Doc.eval src.entry src.bytes call ctx q jsxOpeningEnd = .hit (selfClosing, r) stop last ∧
      stop = r.span.stop ∧ n.span = ⟨l.span.start, stop⟩ ∧
      n.kind = (if selfClosing then .jsxSelfClosingElement else .jsxOpeningElement) ∧
      n.children = name :: ((types.map Delimited.items).toList.flatMap Items.values ++ [attrs]) ∧
      tr = front.append last := by
  obtain ⟨⟨⟨l, name, types, attrs⟩, sc, r⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hit
  obtain ⟨q, front, last, hh, he, rfl⟩ := Doc.eval_seq_hit.mp hp
  have hr := Doc.eval_cut_hit.mp he
  obtain ⟨rfl, _⟩ := jsxOpeningEnd_hit hr
  refine ⟨l, name, types, attrs, q, front, sc, r, last, hh, hr, rfl, ?_⟩
  cases sc <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem jsxTypeClose_split (h : punctuator src pos .tsx = some (.rightShift, stop)) :
    contextualPunctuator src pos .typeDelimiter .tsx = some (.greater, pos + 1) := by
  rw [contextualPunctuator, h]
  rfl

end Spec.TypeScript.Full
