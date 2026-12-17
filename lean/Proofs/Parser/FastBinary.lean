import Proofs.Parser.BinaryLoop
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser.FastBinary

open expression (BinaryLevel)

def outer : BinaryLevel → Spec.Rule
  | .BitwiseOr => .bitwise_or
  | .BitwiseXor => .bitwise_xor
  | .BitwiseAnd => .bitwise_and
  | .ShiftExpr => .shift_expr
  | .Sum => .sum
  | .Term => .term

def tighter : BinaryLevel → Spec.Rule
  | .BitwiseOr => .bitwise_xor
  | .BitwiseXor => .bitwise_and
  | .BitwiseAnd => .shift_expr
  | .ShiftExpr => .sum
  | .Sum => .term
  | .Term => .factor

def operators : BinaryLevel → List BinAlt
  | .BitwiseOr => [⟨.Vbar, .BitOr⟩]
  | .BitwiseXor => [⟨.Circumflex, .BitXor⟩]
  | .BitwiseAnd => [⟨.Amper, .BitAnd⟩]
  | .ShiftExpr => [⟨.LeftShift, .LShift⟩, ⟨.RightShift, .RShift⟩]
  | .Sum => [⟨.Plus, .Add⟩, ⟨.Minus, .Sub⟩]
  | .Term =>
    [⟨.Star, .Mult⟩, ⟨.Slash, .Div⟩, ⟨.DoubleSlash, .FloorDiv⟩,
      ⟨.Percent, .Mod⟩, ⟨.At, .MatMult⟩]

theorem level_ok (m : BinaryLevel) : Level (outer m) (tighter m) (operators m) := by
  cases m <;> refine ⟨rfl, fun _ _ _ _ _ => rfl, ?_, ?_, ?_, ?_⟩ <;>
    first | (solve | simp [outer, tighter, grammar_leader, Spec.Rule.leader, grammar_leftRec,
      Spec.Rule.leftRecursive]) | decide

theorem operators_ok (m : BinaryLevel) : ∀ a ∈ operators m, BinKind a.op := by
  cases m <;> simp [operators, BinKind]

def operand : BinaryLevel → RuleFn
  | .BitwiseOr => expression.parse_bitwise_xor
  | .BitwiseXor => expression.parse_bitwise_and
  | .BitwiseAnd => expression.parse_shift_expr
  | .ShiftExpr => expression.parse_sum
  | .Sum => expression.parse_term
  | .Term => expression.parse_factor

def peek (m : BinaryLevel) : Peek := fun s e => expression.next_operator s e m

theorem peek_eq (s : Parser) (e : Usize) (m : BinaryLevel) :
    peek m s e = probe s e (operators m) := by
  cases m <;> simp only [operators, peek, expression.next_operator, probe]

theorem peek_spec (m : BinaryLevel) : PickSpec (operators m) (peek m) := by
  intro s e
  rw [peek_eq]
  exact probe_spec _ _ _ (operators_ok m)

theorem operand_eq (m : BinaryLevel) (src : Slice U8) (s : Parser) (pos x : Usize) :
    expression.binary_right src s pos x m = operand m src s pos x := by
  cases m <;> unfold expression.binary_right <;> rfl

def loops (m : BinaryLevel) : Loops :=
  fun src pos x s left => expression.binary_more_loop m src s x pos left

theorem loops_eq (m : BinaryLevel) (src : Slice U8) (pos x : Usize)
    (s : Parser) (left : Hit tree.NodeId) :
    loops m src pos x s left = body src pos x (peek m) (operand m) (loops m src pos x) s left := by
  unfold loops
  rw [expression.binary_more_loop]
  simp only [no_match, Std.bind_ok, body, rustTry, peek, operand_eq]
  rfl

def levelRaw (m : BinaryLevel) : RuleFn := raw (operand m) (loops m)

theorem level_raw (toks : Tokens) (src : Slice U8) (x : Usize) (m : BinaryLevel)
    (hr : Room toks) (hN : RuleSpec toks src (tighter m) (operand m) x) :
    RawSpec toks src (outer m) (levelRaw m) x :=
  raw_step toks src x _ _ _ (level_ok m) (peek m) (operand m) (loops m)
    (fun pos => loops_eq m src pos x) (peek_spec m) hr hN

theorem level_step (toks : Tokens) (src : Slice U8) (b : Usize) (m : BinaryLevel)
    (hr : Room toks)
    (hN : ∀ c, c.val + 1 = b.val → RuleSpec toks src (tighter m) (operand m) c) :
    RuleSpec toks src (outer m) (viaDescend (levelRaw m)) b :=
  desc_rule_step toks src _ _ b (fun c hc => level_raw toks src c m hr (hN c hc))

theorem level_total (toks : Tokens) (src : Slice U8) (x : Usize) (m : BinaryLevel)
    (hr : Room toks) (hN : Safe toks src (operand m) x) : Safe toks src (levelRaw m) x :=
  raw_total toks src x _ (peek m) (operand m) (loops m)
    (fun pos => loops_eq m src pos x) (peek_spec m) hr hN

theorem desc_total (toks : Tokens) (src : Slice U8) (b : Usize) (m : BinaryLevel)
    (hr : Room toks) (hN : ∀ c, c.val < b.val → Safe toks src (operand m) c) :
    Safe toks src (viaDescend (levelRaw m)) b := by
  intro s pos hg hp
  by_cases hb : b.val = 0
  · refine WP.spec_mono (viaDescend_zero (levelRaw m) src s pos b hb) ?_
    rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩
    exact ⟨hg, Grow.refl _, trivial⟩
  · refine viaDescend_pos (levelRaw m) src s pos b (by scalar_tac) (fun c hc => ?_)
    exact level_total toks src c m hr (hN c (by scalar_tac)) s pos hg hp

theorem bitwise_or_raw_eq : expression.bitwise_or_raw = levelRaw .BitwiseOr := by
  funext src s pos x
  unfold expression.bitwise_or_raw
  simp only [expression.binary_more, levelRaw, raw, rustTry, no_match, Std.bind_ok, operand, loops]
  rfl

theorem bitwise_or_raw_total (toks : Tokens) (src : Slice U8) (b : Usize)
    (hr : Room toks) (hN : Safe toks src expression.parse_bitwise_xor b) :
    Safe toks src expression.bitwise_or_raw b := by
  rw [bitwise_or_raw_eq]
  exact level_total toks src b .BitwiseOr hr hN

theorem parse_bitwise_and_eq : expression.parse_bitwise_and = viaDescend (levelRaw .BitwiseAnd) := by
  funext src s pos x
  unfold expression.parse_bitwise_and viaDescend
  simp only [expression.binary_more, levelRaw, raw, rustTry, no_match, Std.bind_ok, operand, loops]
  rfl

theorem parse_bitwise_and_total (toks : Tokens) (src : Slice U8) (b : Usize)
    (hr : Room toks) (hN : ∀ c, c.val < b.val → Safe toks src expression.parse_shift_expr c) :
    Safe toks src expression.parse_bitwise_and b := by
  rw [parse_bitwise_and_eq]
  exact desc_total toks src b .BitwiseAnd hr hN

theorem parse_bitwise_xor_eq : expression.parse_bitwise_xor = viaDescend (levelRaw .BitwiseXor) := by
  funext src s pos x
  unfold expression.parse_bitwise_xor viaDescend
  simp only [expression.binary_more, levelRaw, raw, rustTry, no_match, Std.bind_ok, operand, loops]
  rfl

theorem parse_bitwise_xor_total (toks : Tokens) (src : Slice U8) (b : Usize)
    (hr : Room toks) (hN : ∀ c, c.val < b.val → Safe toks src expression.parse_bitwise_and c) :
    Safe toks src expression.parse_bitwise_xor b := by
  rw [parse_bitwise_xor_eq]
  exact desc_total toks src b .BitwiseXor hr hN

theorem parse_shift_expr_eq : expression.parse_shift_expr = viaDescend (levelRaw .ShiftExpr) := by
  funext src s pos x
  unfold expression.parse_shift_expr viaDescend
  simp only [expression.binary_more, levelRaw, raw, rustTry, no_match, Std.bind_ok, operand, loops]
  rfl

theorem parse_shift_expr_total (toks : Tokens) (src : Slice U8) (b : Usize)
    (hr : Room toks) (hN : ∀ c, c.val < b.val → Safe toks src expression.parse_sum c) :
    Safe toks src expression.parse_shift_expr b := by
  rw [parse_shift_expr_eq]
  exact desc_total toks src b .ShiftExpr hr hN

theorem parse_sum_eq : expression.parse_sum = viaDescend (levelRaw .Sum) := by
  funext src s pos x
  unfold expression.parse_sum viaDescend
  simp only [expression.binary_more, levelRaw, raw, rustTry, no_match, Std.bind_ok, operand, loops]
  rfl

theorem parse_sum_total (toks : Tokens) (src : Slice U8) (b : Usize)
    (hr : Room toks) (hN : ∀ c, c.val < b.val → Safe toks src expression.parse_term c) :
    Safe toks src expression.parse_sum b := by
  rw [parse_sum_eq]
  exact desc_total toks src b .Sum hr hN

theorem parse_term_eq : expression.parse_term = viaDescend (levelRaw .Term) := by
  funext src s pos x
  unfold expression.parse_term viaDescend
  simp only [expression.binary_more, levelRaw, raw, rustTry, no_match, Std.bind_ok, operand, loops]
  rfl

theorem parse_term_total (toks : Tokens) (src : Slice U8) (b : Usize)
    (hr : Room toks) (hN : ∀ c, c.val < b.val → Safe toks src expression.parse_factor c) :
    Safe toks src expression.parse_term b := by
  rw [parse_term_eq]
  exact desc_total toks src b .Term hr hN

end seedbed_python.parser.FastBinary
