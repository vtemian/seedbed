import Spec.TypeScript.Full.ReadCombinators

namespace Spec.TypeScript.Initial.Doc

variable {α β : Type} {Out : Rule → Type} {r : Rule} {entry : Option Nat}
  {src : Source} {call : Call Out} {ctx : Context} {pos stop : Nat} {tr : Derivation}

theorem eval_suffix (allow : Context → α → Bool) (head : Form Out r α) (tail : Form Out r β) :
    eval entry src call ctx pos (.suffix allow head tail) =
      bindReply (eval entry src call ctx pos head) (fun x q =>
        if allow ctx x then
          bindReply (optReply q (eval entry src call ctx q tail)) (fun y last => .hit (x, y) last {})
        else .hit (x, none) q {}) := by
  rw [eval]
  cases eval entry src call ctx pos head with
  | fail => rfl
  | hit x q first =>
    cases h : allow ctx x with
    | false => simp [bindReply, h, Derivation.append]
    | true =>
      cases ht : eval entry src call ctx q tail with
      | fail reason => cases reason <;> simp [bindReply, optReply, h, ht, Derivation.append]
      | hit => simp [bindReply, optReply, h, ht, Derivation.append]

theorem eval_suffix_skip (src : Source) (call : Call Out) (ctx : Context) (pos : Nat)
    (allow : Context → α → Bool) (head : Form Out r α) (tail : Form Out r β) {x q first}
    (hit : eval entry src call ctx pos head = .hit x q first) (skip : allow ctx x = false) :
    eval entry src call ctx pos (.suffix allow head tail) = .hit (x, none) q first := by
  rw [eval, hit]
  simp [skip]

variable {allow : Context → α → Bool} {head : Form Out r α} {tail : Form Out r β} {x : α} {y : β}

theorem eval_suffix_some :
    eval entry src call ctx pos (.suffix allow head tail) = .hit (x, some y) stop tr ↔
      ∃ q first rest, eval entry src call ctx pos head = .hit x q first ∧ allow ctx x = true ∧
        eval entry src call ctx q tail = .hit y stop rest ∧ tr = first.append rest := by
  rw [eval]
  cases eval entry src call ctx pos head with
  | fail => simp
  | hit v q first =>
    cases h : allow ctx v <;> cases ht : eval entry src call ctx q tail with
    | fail reason => cases reason <;> simp [h, ht, and_assoc] <;> grind
    | hit => simp [h, ht, and_assoc] <;> grind

theorem eval_suffix_none :
    eval entry src call ctx pos (.suffix allow head tail) = .hit (x, none) stop tr ↔
      eval entry src call ctx pos head = .hit x stop tr ∧
        (allow ctx x = false ∨ eval entry src call ctx stop tail = .fail .miss) := by
  rw [eval]
  cases eval entry src call ctx pos head with
  | fail => simp
  | hit v q first =>
    cases h : allow ctx v <;> cases ht : eval entry src call ctx q tail with
    | fail reason => cases reason <;> simp [h, ht, and_assoc] <;> grind
    | hit => simp [h, ht, and_assoc] <;> grind

end Spec.TypeScript.Initial.Doc
