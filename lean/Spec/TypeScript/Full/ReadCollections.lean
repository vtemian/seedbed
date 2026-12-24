import Spec.TypeScript.Full.ReadHits
import Spec.TypeScript.Delimited
import Spec.TypeScript.Separated
import Spec.TypeScript.Through

namespace Spec.TypeScript.Initial.Doc

variable {Out : Rule → Type} {r : Rule} {α β σ : Type} {entry : Option Nat}
  {src : Source} {call : Call Out} {ctx : Context} {pos stop : Nat} {tr : Derivation}

theorem eval_many_hit {a : Form Out r α} {xs : List α} :
    eval entry src call ctx pos (.many a) = .hit xs stop tr ↔
      xs.length ≤ src.length - pos ∧
        Repeated (fun q => eval entry src call ctx q a) pos xs stop tr := by
  rw [eval_many, gather_hit_iff, Nat.lt_succ_iff]

variable {combine : β → α → β} {head : Form Out r β} {tail : Form Out r α}

theorem eval_foldLeft_hit {value : β} :
    eval entry src call ctx pos (.foldLeft combine head tail) = .hit value stop tr ↔
      ∃ base xs q first rest,
        eval entry src call ctx pos head = .hit base q first ∧
        xs.length ≤ src.length - q ∧
        Repeated (fun p => eval entry src call ctx p tail) q xs stop rest ∧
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
    eval entry src call ctx pos (.foldLeft combine head tail) =
      bindReply (eval entry src call ctx pos head) (fun base q =>
        bindReply (eval entry src call ctx q (.many tail)) (fun xs last =>
          .hit (xs.foldl combine base) last {})) := by
  simp only [Form.foldLeft, eval_map, eval_seq, bindReply_assoc, bindReply_pure]

theorem eval_through_hit {a : Form Out r α} {done : α → Bool} {xs : List α} :
    eval entry src call ctx pos (.through done a) = .hit xs stop tr ↔
      xs.length ≤ src.length - pos + 1 ∧ Through done (fun p => eval entry src call ctx p a) pos xs stop tr := by
  rw [eval, gatherThrough_hit_iff]

variable {item : Form Out r α} {sep : Form Out r σ} {allowTrailing : Bool}

theorem eval_trailing_hit {last : Option σ} :
    eval entry src call ctx pos (.trailing sep allowTrailing) = .hit last stop tr ↔
      match last with
      | none => (allowTrailing = false ∨ eval entry src call ctx pos sep = .fail .miss) ∧
          stop = pos ∧ tr = {}
      | some x => allowTrailing = true ∧ eval entry src call ctx pos sep = .hit x stop tr := by
  cases allowTrailing <;> cases last <;>
    simp [Form.trailing, eval_opt_some, eval_opt_none, eval, eq_comm]

theorem eval_separated1_hit {s : Separated α σ} :
    eval entry src call ctx pos (.separated1 item sep allowTrailing) = .hit s stop tr ↔
      ∃ q last first more ending,
        eval entry src call ctx pos item = .hit s.first q first ∧
        s.rest.length ≤ src.length - q ∧
        Repeated (fun p => eval entry src call ctx p (sep ⋄ item)) q s.rest last more ∧
        eval entry src call ctx last (.trailing sep allowTrailing) = .hit s.trailing stop ending ∧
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

variable {left right : Form Out r Token} {inner : Form Out r α}

theorem eval_delimited_hit {e : Enclosed α} :
    eval entry src call ctx pos (.delimited left inner right) = .hit e stop tr ↔
      ∃ p q first body last, eval entry src call ctx pos left = .hit e.left p first ∧
        eval entry src call ctx p inner = .hit e.value q body ∧
        eval entry src call ctx q right = .hit e.right stop last ∧
        tr = first.append (body.append last) := by
  rw [Form.delimited, eval_map_hit]
  constructor
  · rintro ⟨⟨l, x, t⟩, h, rfl⟩
    obtain ⟨p, first, rest, hl, hr, rfl⟩ := eval_seq_hit.mp h
    obtain ⟨q, body, last, hi, ht, rfl⟩ := eval_seq_hit.mp hr
    exact ⟨p, q, first, body, last, hl, eval_cut_hit.mp hi, eval_cut_hit.mp ht, rfl⟩
  · rintro ⟨p, q, first, body, last, hl, hi, ht, rfl⟩
    refine ⟨(e.left, e.value, e.right), eval_seq_hit.mpr ⟨p, first, _, hl, ?_, rfl⟩, rfl⟩
    exact eval_seq_hit.mpr ⟨q, body, last, eval_cut_hit.mpr hi, eval_cut_hit.mpr ht, rfl⟩

theorem eval_delimited_missing_left (h : eval entry src call ctx pos left = .fail .miss) :
    eval entry src call ctx pos (.delimited left inner right) = .fail .miss := by
  simp only [Form.delimited, eval, h]

variable {l : Token} {p q : Nat} {first body : Derivation} {x : α}

theorem eval_delimited_missing_inner (hl : eval entry src call ctx pos left = .hit l p first)
    (hi : eval entry src call ctx p inner = .fail .miss) :
    eval entry src call ctx pos (.delimited left inner right) = .fail (.syntaxError p) := by
  simp only [Form.delimited, eval, hl, hi]

theorem eval_delimited_missing_right (hl : eval entry src call ctx pos left = .hit l p first)
    (hi : eval entry src call ctx p inner = .hit x q body) (ht : eval entry src call ctx q right = .fail .miss) :
    eval entry src call ctx pos (.delimited left inner right) = .fail (.syntaxError q) := by
  simp only [Form.delimited, eval, hl, hi, ht]

end Spec.TypeScript.Initial.Doc
