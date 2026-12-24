import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.CallEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}
  {phase : ImportPhase} {name names : Option Node}

theorem ImportPhase.isTypeOnly_iff (p : ImportPhase) :
    (p == .typeOnly) = true ↔ p.token = some .kwType := by
  cases p <;> decide

theorem Node.importClause_fields (span : Span) :
    Node.importClause ctx span phase name names = Node.inContext ctx span .importClause
      (.flag (phase.token == some .kwType) (.optionalToken phase.token phase.token_allowed
        (.optional name (.optional names .nil)))) := by
  cases phase <;> rfl

private theorem phaseNegative_hit {src : Read.Input} {a : Body .import_clause Token}
    (hit : Doc.eval src.entry src.bytes call ctx pos (.negative a) = .hit () stop tr) :
    stop = pos ∧ tr = {} := by
  rw [Doc.eval_negative] at hit
  simp only [negativeReply] at hit
  split at hit <;> grind

theorem importPhase_hit {src : Read.Input} {t : Token} (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t)
    (hit : Doc.eval src.entry src.bytes call ctx pos (importPhase (r := .import_clause) phase) = .hit () stop tr) :
    match phase.token with
    | none => stop = pos ∧ tr = {}
    | some kind => t.kind = kind ∧ stop = t.span.stop ∧ tr = { tokens := [t] } := by
  cases phase with
  | ordinary => exact phaseNegative_hit hit
  | typeOnly =>
    obtain ⟨_, hm, _⟩ := Doc.eval_map_hit.mp hit
    obtain ⟨⟨kw, ⟨⟩⟩, hp, _⟩ := Doc.eval_map_hit.mp hm
    obtain ⟨_, _, _, hk, hl, rfl⟩ := Doc.eval_seq_hit.mp hp
    obtain ⟨hkw, kind, rfl, rfl⟩ := Read.normalToken_hit hk
    rw [hs] at hkw
    cases hkw
    rw [Doc.eval] at hl
    split at hl
    · contradiction
    · cases hl
      exact ⟨kind, rfl, rfl⟩
  | deferred =>
    obtain ⟨_, hm, _⟩ := Doc.eval_map_hit.mp hit
    obtain ⟨⟨kw, ⟨⟩⟩, hp, _⟩ := Doc.eval_map_hit.mp hm
    obtain ⟨_, _, _, hk, hn, rfl⟩ := Doc.eval_seq_hit.mp hp
    obtain ⟨hkw, kind, rfl, rfl⟩ := Read.normalToken_hit hk
    rw [hs] at hkw
    cases hkw
    obtain ⟨rfl, rfl⟩ := phaseNegative_hit hn
    exact ⟨kind, rfl, rfl⟩

theorem importBindings_present
    (hit : eval src call ctx pos importBindings = .hit (name, names) stop tr) :
    name.isSome = true ∨ names.isSome = true := by
  dsimp only [importBindings] at hit
  rw [eval] at hit
  split at hit
  · obtain ⟨_, _, eq⟩ := eval_map_hit.mp hit
    cases eq
    exact .inr rfl
  · obtain ⟨⟨_, _⟩, _, eq⟩ := eval_map_hit.mp hit
    cases eq
    exact .inl rfl

theorem clausePart_hit {label : Alternative .import_clause} {node : Node}
    (hit : eval src call ctx pos (clausePart label phase) = .hit node stop tr) :
    ∃ t q first name names rest, scan src pos .normal ctx.mode = .ok t ∧
      eval src call ctx pos (importPhase (r := .import_clause) phase) = .hit () q first ∧
      eval src call ctx q importBindings = .hit (name, names) stop rest ∧
      (name.isSome = true ∨ names.isSome = true) ∧
      node = Node.importClause ctx ⟨t.span.start, stop⟩ phase name names ∧
      node.span = ⟨t.span.start, stop⟩ ∧ node.children = name.toList ++ names.toList ∧
      tr = ⟨first.tokens ++ rest.tokens,
        ⟨.import_clause, label.val, pos, stop⟩ :: (first.marks ++ rest.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨t, ⟨⟩, ⟨a, b⟩, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, ht, hi, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, rfl, rfl⟩ := peek_hit_iff.mp ht
  obtain ⟨q, first, _, phaseHit, tail, rfl⟩ := eval_seq_hit.mp hi
  obtain ⟨_, rest, _, bindings, last, rfl⟩ := eval_seq_hit.mp tail
  rw [eval_here] at last
  cases last
  exact ⟨t, q, first, a, b, rest, hs, phaseHit, bindings, importBindings_present bindings, rfl, rfl,
    by simp [Node.importClause, Node.inContext, Node.children, Fields.children],
    by simp [Derivation.append]⟩

end Spec.TypeScript.Full
