import Spec.TypeScript.Hits
import Spec.TypeScript.Repeated

namespace Spec.TypeScript.Initial

variable {Out : Rule → Type} {r : Rule} {α β : Type}
  {src : Source} {call : Call Out} {ctx : Context} {pos stop : Nat} {tr : Derivation}

def Form.foldLeft (combine : β → α → β) (head : Form Out r β) (tail : Form Out r α) :
    Form Out r β :=
  .map (fun (base, xs) => xs.foldl combine base) (head ⋄ .many tail)

theorem eval_many_hit {a : Form Out r α} {xs : List α} :
    eval src call ctx pos (.many a) = .hit xs stop tr ↔
      xs.length ≤ src.length - pos ∧
        Repeated (fun q => eval src call ctx q a) pos xs stop tr := by
  rw [eval_many, gather_hit_iff, Nat.lt_succ_iff]

variable {combine : β → α → β} {head : Form Out r β} {tail : Form Out r α}

theorem eval_foldLeft_hit {value : β} :
    eval src call ctx pos (.foldLeft combine head tail) = .hit value stop tr ↔
      ∃ base xs q first rest,
        eval src call ctx pos head = .hit base q first ∧
        xs.length ≤ src.length - q ∧
        Repeated (fun p => eval src call ctx p tail) q xs stop rest ∧
        value = xs.foldl combine base ∧ tr = first.append rest := by
  rw [Form.foldLeft, eval_map_hit]
  constructor
  · rintro ⟨⟨base, xs⟩, h, rfl⟩
    obtain ⟨q, first, rest, hh, ht, rfl⟩ := eval_seq_hit.mp h
    obtain ⟨bound, steps⟩ := eval_many_hit.mp ht
    exact ⟨base, xs, q, first, rest, hh, bound, steps, rfl, rfl⟩
  · rintro ⟨base, xs, q, first, rest, hh, bound, steps, rfl, rfl⟩
    exact ⟨(base, xs), eval_seq_hit.mpr
      ⟨q, first, rest, hh, eval_many_hit.mpr ⟨bound, steps⟩, rfl⟩, rfl⟩

theorem eval_foldLeft (combine : β → α → β) (head : Form Out r β) (tail : Form Out r α) :
    eval src call ctx pos (.foldLeft combine head tail) =
      bindReply (eval src call ctx pos head) (fun base q =>
        bindReply (eval src call ctx q (.many tail)) (fun xs last =>
          .hit (xs.foldl combine base) last {})) := by
  simp only [Form.foldLeft, eval_map, eval_seq, bindReply_assoc, bindReply_pure]

end Spec.TypeScript.Initial
