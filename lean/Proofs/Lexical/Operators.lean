import Aeneas
import SeedbedPython.Funs
import Spec.Lexical.Operators
open Aeneas Aeneas.Std Result

namespace Proofs.Lexical

open Spec Spec.Lexical

def longest_bytes (t : List (List Nat × TokenKind)) (w : List Nat) : Option (List Nat × TokenKind) :=
  (t.filter fun op => w.take op.1.length == op.1).foldl
    (fun best op => if best.all fun b => b.1.length < op.1.length then some op else best) none

def op_bytes : List (List Nat × TokenKind) :=
  [ ([43, 61], .PlusEqual)
  , ([45, 61], .MinEqual)
  , ([42, 61], .StarEqual)
  , ([42, 42, 61], .DoubleStarEqual)
  , ([47, 61], .SlashEqual)
  , ([47, 47, 61], .DoubleSlashEqual)
  , ([37, 61], .PercentEqual)
  , ([38, 61], .AmperEqual)
  , ([124, 61], .VbarEqual)
  , ([94, 61], .CircumflexEqual)
  , ([60, 60, 61], .LeftShiftEqual)
  , ([62, 62, 61], .RightShiftEqual)
  , ([64, 61], .AtEqual)
  , ([58, 61], .ColonEqual)
  , ([38], .Amper)
  , ([124], .Vbar)
  , ([94], .Circumflex)
  , ([126], .Tilde)
  , ([60, 60], .LeftShift)
  , ([62, 62], .RightShift)
  , ([60, 61], .LessEqual)
  , ([62, 61], .GreaterEqual)
  , ([60], .Less)
  , ([62], .Greater)
  , ([61, 61], .EqEqual)
  , ([33, 61], .NotEqual)
  , ([40], .Lpar)
  , ([41], .Rpar)
  , ([91], .Lsqb)
  , ([93], .Rsqb)
  , ([123], .Lbrace)
  , ([125], .Rbrace)
  , ([44], .Comma)
  , ([58], .Colon)
  , ([59], .Semi)
  , ([61], .Equal)
  , ([45, 62], .Rarrow)
  , ([43], .Plus)
  , ([45], .Minus)
  , ([42, 42], .DoubleStar)
  , ([42], .Star)
  , ([47, 47], .DoubleSlash)
  , ([47], .Slash)
  , ([37], .Percent)
  , ([46, 46, 46], .Ellipsis)
  , ([46], .Dot)
  , ([64], .At) ]

end Proofs.Lexical

namespace Spec.Lexical

open Proofs.Lexical

theorem op_bytes_eq : OP_outside_fields.map (fun op => (ascii op.1, op.2)) = op_bytes := by
  decide +kernel

theorem ascii_length (s : String) : (ascii s).length = s.length := by
  simp only [ascii, List.length_map]
  exact String.length_toList

theorem isPrefixOf_eq_take (e w : List Nat) : e.isPrefixOf w = (w.take e.length == e) := by
  apply Bool.eq_iff_iff.2
  rw [List.isPrefixOf_iff_prefix, beq_iff_eq, List.prefix_iff_eq_take]
  exact eq_comm

theorem foldl_best_map (l : List (String × TokenKind)) (acc : Option (String × TokenKind)) :
    l.foldl (fun best op =>
        if best.all (fun b => b.1.length < (ascii op.1).length) then some (ascii op.1, op.2)
        else best) (acc.map fun op => (ascii op.1, op.2)) =
      (l.foldl (fun best op => if best.all (fun b => b.1.length < op.1.length) then some op else best)
        acc).map fun op => (ascii op.1, op.2) := by
  induction l generalizing acc with
  | nil => rfl
  | cons op l ih =>
    simp only [List.foldl_cons]
    rw [← ih]
    congr 1
    cases acc with
    | none => rfl
    | some b =>
      simp only [Option.map_some, Option.all_some, ascii_length]
      split <;> rfl

theorem longest_bytes_map (t : List (String × TokenKind)) (w : List Nat) :
    longest_bytes (t.map fun op => (ascii op.1, op.2)) w =
      (longest_symbol t w).map fun op => (ascii op.1, op.2) := by
  unfold longest_bytes longest_symbol
  rw [List.filter_map, List.foldl_map]
  have hp : ((fun op : List Nat × TokenKind => w.take op.1.length == op.1) ∘
      fun op : String × TokenKind => (ascii op.1, op.2)) = fun op => (ascii op.1).isPrefixOf w := by
    funext op
    simp only [Function.comp_apply]
    rw [isPrefixOf_eq_take]
  rw [hp]
  exact foldl_best_map _ none

theorem longest_symbol_bytes (w : List Nat) :
    (longest_symbol OP_outside_fields w).map (fun op => (op.2, op.1.length)) =
      (longest_bytes op_bytes w).map (fun op => (op.2, op.1.length)) := by
  rw [← op_bytes_eq, longest_bytes_map, Option.map_map]
  congr 1
  funext op
  simp [ascii_length]

end Spec.Lexical

namespace Proofs.Lexical

open Spec Spec.Lexical

def op_firsts : List Nat :=
  [44, 59, 46, 43, 45, 42, 47, 60, 62, 61, 37, 38, 124, 94, 64, 126, 40, 41, 91, 93, 123, 125, 58, 33]

end Proofs.Lexical

namespace Spec.Lexical

open Proofs.Lexical

theorem longest_bytes_other (x : Nat) (rest : List Nat) (hx : x ∉ op_firsts) :
    longest_bytes op_bytes (x :: rest) = none := by
  have hall : op_bytes.all (fun e => e.1.head?.any (fun y => op_firsts.contains y)) = true := by
    decide
  have hnil : op_bytes.filter (fun e => (x :: rest).take e.1.length == e.1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he heq
    have hy := List.all_eq_true.1 hall e he
    obtain ⟨w, k⟩ := e
    simp only [beq_iff_eq] at heq
    cases w with
    | nil => simp at hy
    | cons y ys =>
      simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at heq
      simp only [List.head?_cons, Option.any_some, List.contains_iff_mem] at hy
      rw [← heq.1] at hy
      exact hx hy
  unfold longest_bytes
  rw [hnil]
  rfl

theorem longest_bytes_head (x : Nat) (rest : List Nat) :
    longest_bytes op_bytes (x :: rest) =
      longest_bytes (op_bytes.filter (fun e => e.1.head? == some x)) (x :: rest) := by
  have hne : op_bytes.all (fun e => !e.1.isEmpty) = true := by decide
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

theorem op_bytes_44 : op_bytes.filter (fun e => e.1.head? == some 44) = [([44], .Comma)] := by
  decide

theorem op_bytes_59 : op_bytes.filter (fun e => e.1.head? == some 59) = [([59], .Semi)] := by
  decide

theorem op_bytes_46 : op_bytes.filter (fun e => e.1.head? == some 46) = [([46, 46, 46], .Ellipsis), ([46], .Dot)] := by
  decide

theorem op_bytes_43 : op_bytes.filter (fun e => e.1.head? == some 43) = [([43, 61], .PlusEqual), ([43], .Plus)] := by
  decide

theorem op_bytes_45 : op_bytes.filter (fun e => e.1.head? == some 45) = [([45, 61], .MinEqual), ([45, 62], .Rarrow), ([45], .Minus)] := by
  decide

theorem op_bytes_42 : op_bytes.filter (fun e => e.1.head? == some 42) = [([42, 61], .StarEqual), ([42, 42, 61], .DoubleStarEqual), ([42, 42], .DoubleStar), ([42], .Star)] := by
  decide

theorem op_bytes_47 : op_bytes.filter (fun e => e.1.head? == some 47) = [([47, 61], .SlashEqual), ([47, 47, 61], .DoubleSlashEqual), ([47, 47], .DoubleSlash), ([47], .Slash)] := by
  decide

theorem op_bytes_60 : op_bytes.filter (fun e => e.1.head? == some 60) = [([60, 60, 61], .LeftShiftEqual), ([60, 60], .LeftShift), ([60, 61], .LessEqual), ([60], .Less)] := by
  decide

theorem op_bytes_62 : op_bytes.filter (fun e => e.1.head? == some 62) = [([62, 62, 61], .RightShiftEqual), ([62, 62], .RightShift), ([62, 61], .GreaterEqual), ([62], .Greater)] := by
  decide

theorem op_bytes_61 : op_bytes.filter (fun e => e.1.head? == some 61) = [([61, 61], .EqEqual), ([61], .Equal)] := by
  decide

theorem op_bytes_37 : op_bytes.filter (fun e => e.1.head? == some 37) = [([37, 61], .PercentEqual), ([37], .Percent)] := by
  decide

theorem op_bytes_38 : op_bytes.filter (fun e => e.1.head? == some 38) = [([38, 61], .AmperEqual), ([38], .Amper)] := by
  decide

theorem op_bytes_124 : op_bytes.filter (fun e => e.1.head? == some 124) = [([124, 61], .VbarEqual), ([124], .Vbar)] := by
  decide

theorem op_bytes_94 : op_bytes.filter (fun e => e.1.head? == some 94) = [([94, 61], .CircumflexEqual), ([94], .Circumflex)] := by
  decide

theorem op_bytes_64 : op_bytes.filter (fun e => e.1.head? == some 64) = [([64, 61], .AtEqual), ([64], .At)] := by
  decide

theorem op_bytes_126 : op_bytes.filter (fun e => e.1.head? == some 126) = [([126], .Tilde)] := by
  decide

theorem op_bytes_40 : op_bytes.filter (fun e => e.1.head? == some 40) = [([40], .Lpar)] := by
  decide

theorem op_bytes_41 : op_bytes.filter (fun e => e.1.head? == some 41) = [([41], .Rpar)] := by
  decide

theorem op_bytes_91 : op_bytes.filter (fun e => e.1.head? == some 91) = [([91], .Lsqb)] := by
  decide

theorem op_bytes_93 : op_bytes.filter (fun e => e.1.head? == some 93) = [([93], .Rsqb)] := by
  decide

theorem op_bytes_123 : op_bytes.filter (fun e => e.1.head? == some 123) = [([123], .Lbrace)] := by
  decide

theorem op_bytes_125 : op_bytes.filter (fun e => e.1.head? == some 125) = [([125], .Rbrace)] := by
  decide

theorem op_bytes_58 : op_bytes.filter (fun e => e.1.head? == some 58) = [([58, 61], .ColonEqual), ([58], .Colon)] := by
  decide

theorem op_bytes_33 : op_bytes.filter (fun e => e.1.head? == some 33) = [([33, 61], .NotEqual)] := by
  decide

theorem isPrefixOf_window (e w : List Nat) (hl : e.length ≤ 3) (h0 : ∀ v ∈ e, v ≠ 0) :
    e.isPrefixOf w = e.isPrefixOf [w.getD 0 0, w.getD 1 0, w.getD 2 0] := by
  rcases e with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, l⟩⟩⟩⟩
  · simp
  all_goals rcases w with _ | ⟨p, _ | ⟨q, _ | ⟨r, l'⟩⟩⟩
  all_goals simp_all [List.isPrefixOf]
  exact absurd hl (by scalar_tac)

theorem longest_symbol_window (w : List Nat) :
    longest_symbol OP_outside_fields w =
      longest_symbol OP_outside_fields [w.getD 0 0, w.getD 1 0, w.getD 2 0] := by
  have hall : ∀ op ∈ OP_outside_fields, (ascii op.1).length ≤ 3 ∧ ∀ v ∈ ascii op.1, v ≠ 0 := by
    decide +kernel
  unfold longest_symbol
  congr 1
  apply List.filter_congr
  intro op hop
  exact isPrefixOf_window _ w (hall op hop).1 (hall op hop).2

theorem operators_window (s : List Nat) (i : Nat) :
    longest_symbol OP_outside_fields (s.drop i) =
      longest_symbol OP_outside_fields [s.getD i 0, s.getD (i + 1) 0, s.getD (i + 2) 0] := by
  rw [longest_symbol_window]
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem longest_symbol_40 (b c : Nat) :
    (longest_symbol OP_outside_fields [40, b, c]).map (fun op => (op.2, op.1.length)) =
      some (.Lpar, 1) := by
  rw [longest_symbol_bytes, longest_bytes_head, op_bytes_40]
  simp [longest_bytes]

theorem longest_symbol_41 (b c : Nat) :
    (longest_symbol OP_outside_fields [41, b, c]).map (fun op => (op.2, op.1.length)) =
      some (.Rpar, 1) := by
  rw [longest_symbol_bytes, longest_bytes_head, op_bytes_41]
  simp [longest_bytes]

theorem longest_symbol_91 (b c : Nat) :
    (longest_symbol OP_outside_fields [91, b, c]).map (fun op => (op.2, op.1.length)) =
      some (.Lsqb, 1) := by
  rw [longest_symbol_bytes, longest_bytes_head, op_bytes_91]
  simp [longest_bytes]

theorem longest_symbol_93 (b c : Nat) :
    (longest_symbol OP_outside_fields [93, b, c]).map (fun op => (op.2, op.1.length)) =
      some (.Rsqb, 1) := by
  rw [longest_symbol_bytes, longest_bytes_head, op_bytes_93]
  simp [longest_bytes]

theorem longest_symbol_123 (b c : Nat) :
    (longest_symbol OP_outside_fields [123, b, c]).map (fun op => (op.2, op.1.length)) =
      some (.Lbrace, 1) := by
  rw [longest_symbol_bytes, longest_bytes_head, op_bytes_123]
  simp [longest_bytes]

theorem longest_symbol_125 (b c : Nat) :
    (longest_symbol OP_outside_fields [125, b, c]).map (fun op => (op.2, op.1.length)) =
      some (.Rbrace, 1) := by
  rw [longest_symbol_bytes, longest_bytes_head, op_bytes_125]
  simp [longest_bytes]

theorem longest_symbol_58 (b c : Nat) :
    (longest_symbol OP_outside_fields [58, b, c]).map (fun op => (op.2, op.1.length)) =
      some (if b = 61 then (.ColonEqual, 2) else (.Colon, 1)) := by
  rw [longest_symbol_bytes, longest_bytes_head, op_bytes_58]
  by_cases hb : b = 61 <;> simp [longest_bytes, hb]

theorem longest_symbol_33 (b c : Nat) :
    (longest_symbol OP_outside_fields [33, b, c]).map (fun op => (op.2, op.1.length)) =
      if b = 61 then some (.NotEqual, 2) else none := by
  rw [longest_symbol_bytes, longest_bytes_head, op_bytes_33]
  by_cases hb : b = 61 <;> simp [longest_bytes, hb]

end Spec.Lexical

namespace seedbed_python.lexer

open Spec.Lexical Proofs.Lexical

theorem with_equal_eq (next : U8) (plain equal : token.TokenKind) (width : Usize)
    (hw : width.val ≤ 2) :
    with_equal next plain equal width ⦃ p =>
      p.1 = (if next.val = 61 then equal else plain) ∧
      p.2.val = (if next.val = 61 then width.val + 1 else width.val) ⦄ := by
  unfold with_equal
  split
  next hn =>
    step as ⟨i, hi⟩
    have : next.val = 61 := by rw [hn]; rfl
    simp [this, hi]
  next hn =>
    have : next.val ≠ 61 := fun h => hn (UScalar.eq_of_val_eq h)
    simp [this]

theorem operator_eq (a b c : U8) (ha : a.val ∉ ascii "()[]{}:!") :
    operator a b c ⦃ r => r.map (fun p => (p.1, p.2.val)) =
      (longest_symbol OP_outside_fields [a.val, b.val, c.val]).map (fun op => (op.2, op.1.length)) ⦄ := by
  rw [longest_symbol_bytes]
  have hex : ascii "()[]{}:!" = [40, 41, 91, 93, 123, 125, 58, 33] := by decide +kernel
  rw [hex] at ha
  generalize hx : a.val = x at ha ⊢
  unfold operator
  split
  case h_17 =>
    rename_i _ n44 n59 n46 n43 n45 n42 n47 n60 n62 n61 n37 n38 n124 n94 n64 n126
    simp only [WP.spec_ok, Option.map_none]
    have hxf : x ∉ op_firsts := by
      subst hx
      intro hm
      simp only [op_firsts, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h | h | h
      all_goals first
      | exact n44 (UScalar.eq_of_val_eq h)
      | exact n59 (UScalar.eq_of_val_eq h)
      | exact n46 (UScalar.eq_of_val_eq h)
      | exact n43 (UScalar.eq_of_val_eq h)
      | exact n45 (UScalar.eq_of_val_eq h)
      | exact n42 (UScalar.eq_of_val_eq h)
      | exact n47 (UScalar.eq_of_val_eq h)
      | exact n60 (UScalar.eq_of_val_eq h)
      | exact n62 (UScalar.eq_of_val_eq h)
      | exact n61 (UScalar.eq_of_val_eq h)
      | exact n37 (UScalar.eq_of_val_eq h)
      | exact n38 (UScalar.eq_of_val_eq h)
      | exact n124 (UScalar.eq_of_val_eq h)
      | exact n94 (UScalar.eq_of_val_eq h)
      | exact n64 (UScalar.eq_of_val_eq h)
      | exact n126 (UScalar.eq_of_val_eq h)
      | exact ha (by simp [h])
    rw [longest_bytes_other x _ hxf]
    rfl
  all_goals (simp [UScalar.val] at hx; subst hx)
  all_goals rw [longest_bytes_head]
  all_goals simp only [op_bytes_44, op_bytes_59, op_bytes_46, op_bytes_43, op_bytes_45, op_bytes_42,
    op_bytes_47, op_bytes_60, op_bytes_62, op_bytes_61, op_bytes_37, op_bytes_38, op_bytes_124,
    op_bytes_94, op_bytes_64, op_bytes_126]
  all_goals (
    try unfold dot
    try unfold minus
    try unfold star
    try unfold slash
    try unfold less
    try unfold greater)
  all_goals repeat' (first | split | (step with with_equal_eq as ⟨p, hp1, hp2⟩))
  all_goals simp only [bind_ok, WP.spec_ok, Option.map_some]
  all_goals first
    | (split_ifs at * <;> simp_all [UScalar.eq_equiv, longest_bytes])
    | simp_all [UScalar.eq_equiv, longest_bytes]

end seedbed_python.lexer
