import Spec.TypeScript.Fold
import Spec.TypeScript.Tree

namespace Spec.TypeScript.Initial

structure Separated (α σ : Type) where
  first : α
  rest : List (σ × α)
  trailing : Option σ

variable {Out : Rule → Type} {r : Rule} {α σ : Type}

def Separated.values (s : Separated α σ) : List α := s.first :: s.rest.map Prod.snd

def Form.trailing (sep : Form Out r σ) (allowed : Bool) : Form Out r (Option σ) :=
  if allowed then opt sep else .map (fun _ => none) .here

def Form.separated1 (item : Form Out r α) (sep : Form Out r σ) (allowTrailing : Bool) :
    Form Out r (Separated α σ) :=
  .map (fun (first, rest, last) => ⟨first, rest, last⟩)
    (item ⋄ .many (sep ⋄ item) ⋄ .trailing sep allowTrailing)

def Form.commaItems (item : Form Out r α) (allowEmpty allowTrailing : Bool) :
    Form Out r (Items α) :=
  let group := item.separated1 (.tok .normal .comma) allowTrailing
  let body := if allowEmpty then opt group else .map some group
  .map (fun (start, entries, stop) =>
    match entries with
    | none => ⟨⟨start, stop⟩, [], false⟩
    | some s => ⟨⟨start, stop⟩, s.values, s.trailing.isSome⟩)
    (.here ⋄ body ⋄ .here)

variable {src : Source} {call : Call Out} {ctx : Context} {pos stop : Nat} {tr : Derivation}
  {item : Form Out r α} {sep : Form Out r σ} {allowTrailing allowEmpty : Bool}

theorem eval_trailing_hit {last : Option σ} :
    eval src call ctx pos (.trailing sep allowTrailing) = .hit last stop tr ↔
      match last with
      | none => (allowTrailing = false ∨ eval src call ctx pos sep = .fail .miss) ∧
          stop = pos ∧ tr = {}
      | some x => allowTrailing = true ∧ eval src call ctx pos sep = .hit x stop tr := by
  cases allowTrailing <;> cases last <;>
    simp [Form.trailing, eval_opt_some, eval_opt_none, eval, eq_comm]

theorem eval_separated1_hit {s : Separated α σ} :
    eval src call ctx pos (.separated1 item sep allowTrailing) = .hit s stop tr ↔
      ∃ q last first more ending,
        eval src call ctx pos item = .hit s.first q first ∧
        s.rest.length ≤ src.length - q ∧
        Repeated (fun p => eval src call ctx p (sep ⋄ item)) q s.rest last more ∧
        eval src call ctx last (.trailing sep allowTrailing) = .hit s.trailing stop ending ∧
        tr = first.append (more.append ending) := by
  rw [Form.separated1, eval_map_hit]
  constructor
  · rintro ⟨⟨x, xs, t⟩, h, rfl⟩
    obtain ⟨q, first, rest, hx, hr, rfl⟩ := eval_seq_hit.mp h
    obtain ⟨last, more, ending, hxs, ht, rfl⟩ := eval_seq_hit.mp hr
    obtain ⟨bound, steps⟩ := eval_many_hit.mp hxs
    exact ⟨q, last, first, more, ending, hx, bound, steps, ht, rfl⟩
  · rintro ⟨q, last, first, more, ending, hx, bound, steps, ht, rfl⟩
    exact ⟨(s.first, s.rest, s.trailing), eval_seq_hit.mpr
      ⟨q, first, _, hx, eval_seq_hit.mpr
        ⟨last, more, ending, eval_many_hit.mpr ⟨bound, steps⟩, ht, rfl⟩, rfl⟩, rfl⟩

def commaReply (start : Nat) (allowEmpty : Bool) : Reply (Separated α Token) → Reply (Items α)
  | .fail .miss =>
    if allowEmpty then .hit ⟨⟨start, start⟩, [], false⟩ start {} else .fail .miss
  | .fail reason => .fail reason
  | .hit s last trace => .hit ⟨⟨start, last⟩, s.values, s.trailing.isSome⟩ last trace

theorem eval_commaItems :
    eval src call ctx pos (.commaItems item allowEmpty allowTrailing) =
      commaReply pos allowEmpty (eval src call ctx pos (.separated1 item (tok .comma) allowTrailing)) := by
  cases allowEmpty <;>
    simp only [Form.commaItems, tok, Bool.false_eq_true, ↓reduceIte, eval_opt, eval]
  all_goals
    cases eval src call ctx pos (.separated1 item (.tok .normal .comma) allowTrailing) with
    | fail reason => cases reason <;> rfl
    | hit => simp [optReply, commaReply, Derivation.append]

theorem commaItems_span {items : Items α}
    (h : eval src call ctx pos (.commaItems item allowEmpty allowTrailing) = .hit items stop tr) :
    items.span = ⟨pos, stop⟩ ∧ (items.values = [] →
      allowEmpty = true ∧ stop = pos ∧ items.trailingComma = false ∧ tr = {}) := by
  rw [eval_commaItems] at h
  generalize eval src call ctx pos (.separated1 item (tok .comma) allowTrailing) = result at h
  cases result with
  | fail reason => cases reason <;> cases allowEmpty <;> cases h <;> simp
  | hit => cases h; simp [Separated.values]

theorem commaItems_trailing {items : Items α}
    (h : eval src call ctx pos (.commaItems item allowEmpty allowTrailing) = .hit items stop tr)
    (ht : items.trailingComma = true) :
    allowTrailing = true ∧ ∃ q token trace,
      eval (Out := Out) (owner := r) src call ctx q (tok .comma) = .hit token stop trace := by
  rw [eval_commaItems] at h
  generalize he : eval src call ctx pos (.separated1 item (tok .comma) allowTrailing) = result at h
  cases result with
  | fail reason => cases reason <;> cases allowEmpty <;> cases h <;> contradiction
  | hit s last trace =>
    cases h
    change s.trailing.isSome = true at ht
    obtain ⟨token, heq⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨_, q, _, _, ending, _, _, _, hc, _⟩ := eval_separated1_hit.mp he
    rw [heq, eval_trailing_hit] at hc
    exact ⟨hc.1, q, token, ending, hc.2⟩

end Spec.TypeScript.Initial
