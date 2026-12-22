import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full

open Initial (Context Derivation run)

def Nullable (r : Rule) : Prop :=
  ∃ (src : Source) (ctx : Context) (pos depth : Nat) (v : Value r) (tr : Derivation),
    pos ≤ src.length ∧ run grammar src depth r ctx pos = .hit v pos tr

private def emptyContext : Rule → Context
  | .jsx_children => (Context.root .tsx).enter (.jsx (.child []))
  | _ => .root .tsx

private def emptyHit (r : Rule) : Bool :=
  match run grammar [] (ranks.fuel []) r (emptyContext r) 0 with
  | .hit _ stop tr => stop == 0 && tr.tokens.isEmpty
  | .fail _ => false

private theorem empty_checked (r : Rule) : (ranks.strict r || emptyHit r) = true := by
  cases r <;> decide +kernel

theorem nullable_empty {r : Rule} (h : ranks.strict r = false) :
    ∃ (ctx : Context) (v : Value r) (tr : Derivation),
      run grammar [] (ranks.fuel []) r ctx 0 = .hit v 0 tr ∧ tr.tokens = [] := by
  have ok := empty_checked r
  rw [h] at ok
  change emptyHit r = true at ok
  unfold emptyHit at ok
  cases he : run grammar [] (ranks.fuel []) r (emptyContext r) 0 with
  | fail => rw [he] at ok; contradiction
  | hit v stop tr =>
    rw [he] at ok
    obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp ok
    obtain rfl := beq_iff_eq.mp hs
    exact ⟨emptyContext r, v, tr, he, by simpa using ht⟩

theorem strict_progress {r : Rule} {src : Source} {ctx : Context} {pos stop depth : Nat}
    {v : Value r} {tr : Derivation} (h : ranks.strict r = true) (hp : pos ≤ src.length)
    (hit : run grammar src depth r ctx pos = .hit v stop tr) :
    pos < stop ∧ stop ≤ src.length :=
  Initial.Ranks.run_progress grammar_checked h hp hit

theorem nullable_iff (r : Rule) : Nullable r ↔ ranks.strict r = false := by
  constructor
  · rintro ⟨src, ctx, pos, depth, v, tr, hp, hit⟩
    cases h : ranks.strict r with
    | false => rfl
    | true => exact False.elim (Nat.lt_irrefl pos (strict_progress h hp hit).1)
  · intro h
    obtain ⟨ctx, v, tr, hit, _⟩ := nullable_empty h
    exact ⟨[], ctx, 0, ranks.fuel [], v, tr, Nat.zero_le _, hit⟩

end Spec.TypeScript.Full
