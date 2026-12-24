import Proofs.TypeScript.Parser.FullItems
open Aeneas Aeneas.Std

namespace seedbed_typescript.parser.full

open Spec.TypeScript

def AccessRel (src : Source) (s : Parser) (a : Access) (v : Full.Access) : Prop :=
  resolveAccess src (decode src s.nodes.val) a = some v

structure SuffixRel (src : Source) (s : Parser) (p : Suffix) (v : Full.Suffix) : Prop where
  action : AccessRel src s p.action v.access
  stop : v.stop = p.stop.val
  bound : p.stop.val ≤ src.length

inductive Parts (src : Source) (s : Parser) :
    Nat → List Suffix → List Full.Suffix → Nat → Prop where
  | nil {p} : Parts src s p [] [] p
  | cons {p x v xs vs stop} (rel : SuffixRel src s x v) (lt : p < x.stop.val)
      (rest : Parts src s x.stop.val xs vs stop) :
      Parts src s p (x :: xs) (v :: vs) stop

structure ChainRel (src : Source) (s : Parser) (c : Chain) (v : Initial.Chain Full.Node)
    (stop : Nat) : Prop where
  question : Means src s c.question v.questionDot
  first : SuffixRel src s c.first v.first
  rest : Parts src s c.first.stop.val c.rest.val v.rest c.stop.val
  cursor : stop = c.stop.val

variable {src : Source} {s t : Parser} {a : Access} {v : Full.Access} {p q r : Nat}
  {xs ys : List Suffix} {vs ws : List Full.Suffix} {x : Suffix} {step : Full.Suffix}

private theorem items_growth {items : Items} {nodes : Initial.Items Full.Node}
    (ok : resolveItems src (decode src s.nodes.val) items = some nodes)
    (hp : s.nodes.val <+: t.nodes.val) :
    resolveItems src (decode src t.nodes.val) items = some nodes :=
  (ItemsRel.grow (stop := items.span.stop.val) ⟨rfl, ok⟩ hp).2

theorem AccessRel.grow (h : AccessRel src s a v) (hp : s.nodes.val <+: t.nodes.val) :
    AccessRel src t a v := by
  unfold AccessRel at h ⊢
  cases a with
  | NonNull => exact h
  | Property | Element =>
    obtain ⟨n, hi, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Option.map_eq_some_iff.mpr ⟨n, Means.grow hi hp, rfl⟩
  | Call types args =>
    cases types with
    | none =>
      obtain ⟨n, hi, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Option.map_eq_some_iff.mpr ⟨n, items_growth hi hp, rfl⟩
    | some types =>
      obtain ⟨ts, ht, rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨n, hi, rfl⟩ := Option.map_eq_some_iff.mp rest
      exact Option.bind_eq_some_iff.mpr ⟨ts, items_growth ht hp,
        Option.map_eq_some_iff.mpr ⟨n, items_growth hi hp, rfl⟩⟩
  | Tagged types tag =>
    cases types with
    | none =>
      obtain ⟨n, hi, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Option.map_eq_some_iff.mpr ⟨n, Means.grow hi hp, rfl⟩
    | some types =>
      obtain ⟨ts, ht, rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨n, hi, rfl⟩ := Option.map_eq_some_iff.mp rest
      exact Option.bind_eq_some_iff.mpr ⟨ts, items_growth ht hp,
        Option.map_eq_some_iff.mpr ⟨n, Means.grow hi hp, rfl⟩⟩

theorem SuffixRel.grow (h : SuffixRel src s x step) (hp : s.nodes.val <+: t.nodes.val) :
    SuffixRel src t x step := ⟨h.action.grow hp, h.stop, h.bound⟩

theorem Parts.grow (h : Parts src s p xs vs q) (hp : s.nodes.val <+: t.nodes.val) :
    Parts src t p xs vs q := by
  induction h with
  | nil => exact .nil
  | cons rel lt _ ih => exact .cons (rel.grow hp) lt ih

theorem Parts.append (h : Parts src s p xs vs q) (tail : Parts src s q ys ws r) :
    Parts src s p (xs ++ ys) (vs ++ ws) r := by
  induction h with
  | nil => exact tail
  | cons rel lt _ ih => exact .cons rel lt (ih tail)

theorem Parts.bounds (h : Parts src s p xs vs q) : p + xs.length ≤ q := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons rel lt _ ih =>
    rw [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right lt _) ih

end seedbed_typescript.parser.full
