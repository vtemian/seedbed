import Spec.TypeScript.Hits

namespace Spec.TypeScript.Initial

structure Enclosed (α : Type) where
  left : Token
  value : α
  right : Token
  deriving DecidableEq

def Enclosed.span {α : Type} (e : Enclosed α) : Span :=
  ⟨e.left.span.start, e.right.span.stop⟩

variable {Out : Rule → Type} {r : Rule} {α : Type}

def Form.delimited (left : Form Out r Token) (inner : Form Out r α) (right : Form Out r Token) :
    Form Out r (Enclosed α) :=
  .map (fun (l, x, t) => ⟨l, x, t⟩) (left ⋄ .cut inner ⋄ .cut right)

variable {src : Source} {call : Call Out} {ctx : Context} {pos stop : Nat} {tr : Derivation}
  {left right : Form Out r Token} {inner : Form Out r α}

theorem eval_delimited_hit {e : Enclosed α} :
    eval src call ctx pos (.delimited left inner right) = .hit e stop tr ↔
      ∃ p q first body last, eval src call ctx pos left = .hit e.left p first ∧
        eval src call ctx p inner = .hit e.value q body ∧
        eval src call ctx q right = .hit e.right stop last ∧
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

theorem eval_delimited_missing_left (h : eval src call ctx pos left = .fail .miss) :
    eval src call ctx pos (.delimited left inner right) = .fail .miss := by
  simp only [Form.delimited, eval, h]

variable {l : Token} {p q : Nat} {first body : Derivation} {x : α}

theorem eval_delimited_missing_inner (hl : eval src call ctx pos left = .hit l p first)
    (hi : eval src call ctx p inner = .fail .miss) :
    eval src call ctx pos (.delimited left inner right) = .fail (.syntaxError p) := by
  simp only [Form.delimited, eval, hl, hi]

theorem eval_delimited_missing_right (hl : eval src call ctx pos left = .hit l p first)
    (hi : eval src call ctx p inner = .hit x q body) (ht : eval src call ctx q right = .fail .miss) :
    eval src call ctx pos (.delimited left inner right) = .fail (.syntaxError q) := by
  simp only [Form.delimited, eval, hl, hi, ht]

end Spec.TypeScript.Initial
