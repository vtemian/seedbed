import Proofs.Parser.AssignmentTotal
import Proofs.Parser.IdList
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def NameSeqOk (toks : alloc.vec.Vec token.Token) (q : statement.NameSequence) : Prop :=
  q.«end».val ≤ toks.val.length ∧ q.items.val.length ≤ q.«end».val + 1

def NamesEnd (toks : alloc.vec.Vec token.Token) (pos : Usize) :
    core.result.Result (Option statement.GatheredNames) error.ParseError → Prop
  | .Ok (some g) => pos.val + 1 ≤ g.«end».val ∧ g.«end».val ≤ toks.val.length
  | .Ok none => True
  | .Err _ => True

@[step]
theorem singleton_range_spec (range : text.TextRange) :
    action.singleton_range range ⦃ v => v.val.length = 1 ⦄ := by
  unfold action.singleton_range
  step*

@[step]
theorem repeat_name_loop_total (toks : alloc.vec.Vec token.Token) (s : Parser)
    (q : statement.NameSequence) (hg : Good toks s) (hq : NameSeqOk toks q) :
    statement.repeat_name_loop s q ⦃ r => NameSeqOk toks ⟨r.1, r.2⟩ ∧ q.«end».val ≤ r.2.val ⦄ := by
  unfold statement.repeat_name_loop
  step*
  all_goals first
    | (simp_all [NameSeqOk]; done)
    | (simp_all [NameSeqOk]; scalar_tac)
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem repeat_name_total (toks : alloc.vec.Vec token.Token) (s : Parser)
    (q : statement.NameSequence) (hg : Good toks s) (hq : NameSeqOk toks q) :
    statement.repeat_name s q ⦃ r => NameSeqOk toks r ∧ q.«end».val ≤ r.«end».val ⦄ := by
  unfold statement.repeat_name
  step*

@[step]
theorem gathered_names_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hr : Room toks) :
    statement.gathered_names s pos ⦃ r s' => Good toks s' ∧ Grow s s' ∧ NamesEnd toks pos r ∧
      ∀ e, r = .Err e → (viewOf s').Big ⦄ := by
  unfold statement.gathered_names
  step*
  · simp_all [NameSeqOk]
  · have hl := list_post toks s hg t (by assumption) (by assumption)
    refine ⟨hl.1, hl.2.1, ?_, ?_⟩
    · simp_all [NameSeqOk, NamesEnd, unbranch]
    · simp_all [unbranch]
  · have hl := list_post toks s hg t (by assumption) (by assumption)
    refine ⟨hl.1, hl.2.1, ?_, ?_⟩
    · simp_all [NamesEnd, unbranch]
    · rcases residual with x | e
      · cases x
      · intro e' he'
        exact r_post2 e (by simp_all [unbranch])
  · refine ⟨hg, Grow.refl _, trivial, ?_⟩
    intro e he
    cases he

@[step]
theorem parse_global_stmt_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) (hr : Room toks) :
    statement.parse_global_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_global_stmt
  step*
  all_goals first
    | close_post
    | close_side
    | (simp_all [NamesEnd, unbranch]; done)
    | (simp_all [NamesEnd, unbranch]; scalar_tac)

@[step]
theorem parse_nonlocal_stmt_total (toks : alloc.vec.Vec token.Token) (src : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) (hr : Room toks) :
    statement.parse_nonlocal_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_nonlocal_stmt
  step*
  all_goals first
    | close_post
    | close_side
    | (simp_all [NamesEnd, unbranch]; done)
    | (simp_all [NamesEnd, unbranch]; scalar_tac)

@[step]
theorem assert_message_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    statement.assert_message src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.assert_message
  auto_total

@[step]
theorem type_alias_statement_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (hD : AllD toks b) (_hr : Room toks) (_hp : pos.val ≤ toks.val.length) :
    statement.type_alias_statement src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.type_alias_statement
  auto_total

theorem parse_del_stmt_total (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    statement.parse_del_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_del_stmt
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_yield_stmt_total (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    statement.parse_yield_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_yield_stmt
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_assert_stmt_total (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    statement.parse_assert_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_assert_stmt
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

theorem parse_type_alias_total (toks : alloc.vec.Vec token.Token) (b : Usize) (_hr : Room toks)
    (ih : ∀ b' : Usize, b'.val < b.val → AllD toks b') (src : Slice U8) (s : Parser) (pos : Usize)
    (hg : Good toks s) (_hp : pos.val ≤ toks.val.length) :
    statement.parse_type_alias src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold statement.parse_type_alias
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := ih v (by have := hr0 v rfl; scalar_tac)
    auto_total
  | Err e => auto_total

end seedbed_python.parser
