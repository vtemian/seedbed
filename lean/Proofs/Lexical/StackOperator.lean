import Proofs.Lexical.StackLexText
import Proofs.Lexical.Operators
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical.Stacks

open Spec.Lexical seedbed_python seedbed_python.lexer seedbed_python.lexer.interpolated_string
  Proofs.Lexical.Middles seedbed_python.parser

def bracketFirst : Spec.TokenKind → Option Nat
  | .Lpar => some 40
  | .Lsqb => some 91
  | .Lbrace => some 123
  | .Rpar => some 41
  | .Rsqb => some 93
  | .Rbrace => some 125
  | .Colon => some 58
  | .ColonEqual => some 58
  | _ => none

theorem ascii_bang : ascii "!" = [33] := by decide +kernel

theorem ascii_special : ascii "()[]{}:!" = [40, 41, 91, 93, 123, 125, 58, 33] := by decide +kernel

theorem op_inside_eq (w : List Nat) (h : w.getD 0 0 ≠ 33) :
    longest_symbol OP w = longest_symbol OP_outside_fields w := by
  unfold longest_symbol OP_outside_fields
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro op _
  by_cases hop : op.1 = "!"
  · have hp : (ascii op.1).isPrefixOf w = false := by
      rw [hop, ascii_bang]
      cases w with
      | nil => rfl
      | cons y ys =>
        have hy : y ≠ 33 := h
        simp [List.isPrefixOf, hy]
    simp [hp]
  · simp [hop]

theorem code_map (st : Stack) (s : List Nat) (i : Nat) (h : s.getD i 0 ≠ 33) :
    longest_symbol (code_symbols st) (s.drop i) =
      longest_symbol OP_outside_fields [s.getD i 0, s.getD (i + 1) 0, s.getD (i + 2) 0] := by
  rw [← operators_window]
  unfold code_symbols
  split
  · apply op_inside_eq
    rw [Spec.Lexical.drop_getD, Nat.add_zero]
    exact h
  · rfl

theorem longest_bytes_head_of (t : List (List Nat × Spec.TokenKind))
    (hne : t.all (fun e => !e.1.isEmpty) = true) (x : Nat) (rest : List Nat) :
    longest_bytes t (x :: rest) =
      longest_bytes (t.filter (fun e => e.1.head? == some x)) (x :: rest) := by
  unfold longest_bytes
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro e he
  obtain ⟨w, k⟩ := e
  have hw := List.all_eq_true.1 hne _ he
  cases w with
  | nil => simp at hw
  | cons y ys =>
    simp only [List.length_cons, List.take_succ_cons, List.head?_cons]
    by_cases hy : x = y
    · subst hy
      simp
    · simp [hy, Ne.symm hy]

theorem op_nonempty : (OP.map fun op => (ascii op.1, op.2)).all (fun e => !e.1.isEmpty) = true := by
  decide +kernel

theorem op_bang_filter : (OP.map fun op => (ascii op.1, op.2)).filter (fun e => e.1.head? == some 33) =
    [([33, 61], .NotEqual), ([33], .Exclamation)] := by
  decide +kernel

theorem longest_symbol_bytes_of (t : List (String × Spec.TokenKind)) (w : List Nat) :
    (longest_symbol t w).map (fun op => (op.2, op.1.length)) =
      (longest_bytes (t.map fun op => (ascii op.1, op.2)) w).map (fun op => (op.2, op.1.length)) := by
  rw [longest_bytes_map, Option.map_map]
  congr 1
  funext op
  simp [ascii_length]

theorem bang_map (st : Stack) (rest : List Nat) :
    (longest_symbol (code_symbols st) (33 :: rest)).map (fun op => (op.2, op.1.length)) =
      if rest.getD 0 0 = 61 then some (.NotEqual, 2)
      else if inside_fstring st then some (.Exclamation, 1) else none := by
  unfold code_symbols
  split
  · next hin =>
    rw [longest_symbol_bytes_of, longest_bytes_head_of _ op_nonempty, op_bang_filter]
    cases rest with
    | nil => simp [longest_bytes]
    | cons y ys => by_cases hy : y = 61 <;> simp [longest_bytes, hy]
  · next hin =>
    rw [longest_symbol_window]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [longest_symbol_33]

theorem symbol_of_map (o : Option (String × Spec.TokenKind)) (k : Spec.TokenKind) (n : Nat)
    (h : o.map (fun op => (op.2, op.1.length)) = some (k, n)) :
    ∃ text, o = some (text, k) ∧ text.length = n := by
  cases o with
  | none => cases h
  | some op =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨op.1, by rw [← h.1], h.2⟩

theorem foldl_best_mem (l : List (String × Spec.TokenKind)) (acc : Option (String × Spec.TokenKind))
    (op : String × Spec.TokenKind)
    (h : l.foldl (fun best op => if best.all (fun b => b.1.length < op.1.length) then some op else best)
      acc = some op) : acc = some op ∨ op ∈ l := by
  induction l generalizing acc with
  | nil => exact Or.inl h
  | cons a l ih =>
    simp only [List.foldl_cons] at h
    rcases ih _ h with h' | h'
    · split at h'
      · cases h'
        exact Or.inr List.mem_cons_self
      · exact Or.inl h'
    · exact Or.inr (List.mem_cons_of_mem _ h')

theorem longest_symbol_mem (t : List (String × Spec.TokenKind)) (w : List Nat)
    (op : String × Spec.TokenKind) (h : longest_symbol t w = some op) :
    op ∈ t ∧ (ascii op.1).isPrefixOf w = true := by
  unfold longest_symbol at h
  rcases foldl_best_mem _ none op h with h' | h'
  · cases h'
  · exact List.mem_filter.1 h'

theorem op_firsts_of_kind :
    OP_outside_fields.all (fun op => (bracketFirst op.2).all fun y => (ascii op.1).head? == some y) =
      true := by
  decide +kernel

theorem bracketFirst_mem (k : Spec.TokenKind) (y : Nat) (h : bracketFirst k = some y) :
    y ∈ ascii "()[]{}:!" := by
  rw [ascii_special]
  unfold bracketFirst at h
  split at h <;> cases h <;> decide

theorem other_kind (x b c : Nat) (hx : x ∉ ascii "()[]{}:!") (text : String) (kind : Spec.TokenKind)
    (h : longest_symbol OP_outside_fields [x, b, c] = some (text, kind)) : bracketFirst kind = none := by
  obtain ⟨hmem, hpre⟩ := longest_symbol_mem _ _ _ h
  have hall := List.all_eq_true.1 op_firsts_of_kind _ hmem
  cases hk : bracketFirst kind with
  | none => rfl
  | some y =>
    exfalso
    simp only [hk, Option.all_some, beq_iff_eq] at hall
    cases ha : ascii text with
    | nil =>
      simp only [ha] at hall
      cases hall
    | cons z zs =>
      simp only [ha, List.head?_cons, Option.some.injEq] at hall hpre
      simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at hpre
      subst hall
      rw [hpre.1] at hk
      exact hx (bracketFirst_mem _ _ hk)

end Proofs.Lexical.Stacks
