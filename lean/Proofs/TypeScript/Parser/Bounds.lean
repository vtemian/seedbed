import Spec.TypeScript.Grammar

namespace seedbed_typescript.parser

open Spec.TypeScript Spec.TypeScript.Initial

theorem tok_bounds {Out : Rule → Type} {src : Source} {call : Call Out} {ctx : Context}
    {pos q : Nat} {r : Rule} {g : Goal} {k : TokenKind} {t : Token} {tr : Derivation}
    (h : eval (owner := r) src call ctx pos (.tok g k) = .hit t q tr) :
    t.span.start < q ∧ t.span.stop = q ∧ pos < q ∧ q ≤ src.length := by
  rw [eval] at h
  split at h
  · contradiction
  next v hs =>
    split at h
    next hk =>
      cases h
      exact ⟨by simpa [hk.2] using (scan_valid hs).1.2.2, rfl, scan_progress hs hk.2⟩
    · contradiction

theorem seq_hit {src : Source} {call : Call Value} {ctx : Context} {pos q : Nat}
    {r : Rule} {α β : Type} {a : Body r α} {b : Body r β} {v : α × β} {tr : Derivation}
    (h : eval src call ctx pos (a ⋄ b) = .hit v q tr) :
    ∃ p ta tb, eval src call ctx pos a = .hit v.1 p ta ∧ eval src call ctx p b = .hit v.2 q tb := by
  rw [eval] at h
  split at h
  · contradiction
  next x p ta ha =>
    split at h
    · contradiction
    next y last tb hb =>
      cases h
      exact ⟨p, ta, tb, ha, hb⟩

end seedbed_typescript.parser
