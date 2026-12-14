import Proofs.Parser.TopA
import Proofs.Parser.Forced
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem HitList.hitEnd {toks : alloc.vec.Vec token.Token} {pos : Usize}
    {r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError}
    (h : HitList toks pos r) : HitEnd toks pos r := by
  rcases r with (_ | o) | e
  · trivial
  · exact ⟨h.1, h.2.1⟩
  · trivial

@[step]
theorem forced_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (kind : token.TokenKind) (hg : Good toks s) :
    forced s pos kind ⦃ r => ∀ e, r = .Ok e → pos.val < toks.val.length ∧ e.val = pos.val + 1 ⦄ := by
  unfold forced
  step as ⟨b, hb⟩
  split
  · step*
  · step*

theorem forced_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (kind : token.TokenKind) (hk : ∀ k', k'.read_discriminant = kind.read_discriminant ↔ k' = kind)
    (hg : Good toks s) :
    forced s pos kind ⦃ r =>
      (∀ e, r = .Ok e → e.val = pos.val + 1 ∧ Spec.kindAt (specToks toks) pos.val = some kind) ∧
      (∀ x, r = .Err x → ∃ off, x = .InvalidSyntax off ∧
        Spec.kindAt (specToks toks) pos.val ≠ some kind) ⦄ := by
  unfold forced
  step with at_kind_spec s pos kind hk as ⟨b, hb⟩
  have ht : s.tokens = toks := hg.1
  split
  · rename_i hbt
    step*
    subst hbt
    obtain ⟨h, hh⟩ := hb.1 rfl
    refine ⟨fun e he => ?_, fun x hx => by cases hx⟩
    cases he
    refine ⟨by simp_all, ?_⟩
    subst ht
    simp [Spec.kindAt, specToks, specTok, List.getElem?_eq_getElem h, hh]
  · rename_i hbf
    step*
    refine ⟨fun e he => (by cases he), fun x hx => ?_⟩
    injection hx with hx
    refine ⟨_, hx.symm, ?_⟩
    subst ht
    intro hc
    apply hbf
    rw [hb]
    simp only [Spec.kindAt, specToks, List.getElem?_map] at hc
    cases hq : s.tokens.val[pos.val]? with
    | none => simp [hq] at hc
    | some t =>
      rw [hq] at hc
      simp only [Option.map_some, Option.some.injEq] at hc
      have hl := (List.getElem?_eq_some_iff.mp hq)
      obtain ⟨hlt, hteq⟩ := hl
      exact ⟨hlt, by rw [hteq]; simpa [specTok] using hc⟩

theorem finish_solid_range (toks : alloc.vec.Vec token.Token) (s : Parser) (kind : tree.NodeKind)
    (pos e : Usize) (hg : Good toks s) (hr : Room toks) :
    action.finish_solid s kind pos e ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val = s.arena.nodes.val.length ∧ ∃ a c : Usize,
        a.val = (s.tokens.val[pos.val]?.map (fun t => t.range.start.val)).getD 0 ∧
        c.val = solidStop s.tokens.val e.val pos.val ∧
        viewOf s' = (viewOf s).push ⟨kind, ⟨a, c⟩⟩) ⦄ := by
  unfold action.finish_solid
  step with start_offset_val s pos as ⟨a, ha⟩
  step with last_solid_end_exact s e pos as ⟨c, hc⟩
  step with tree_push_spec s.arena _ hr.1 as ⟨r, t', hp⟩
  have hq := push_post toks s _ hg r t' hp
  rcases hp with ⟨rfl, rfl, hgt⟩ | ⟨id, rfl, hid, hv⟩
  · step*
    all_goals first
      | (simp_all [unbranch]; done)
      | (cases residual with
         | Ok x => exact nomatch x
         | Err _ => simp_all [unbranch, resErr, View.Big, viewOf, treeView])
  · step*
    all_goals first
      | (cases residual with
         | Ok x => exact nomatch x
         | Err _ => simp_all [unbranch])
      | (refine ⟨hq.1, hq.2.1, Or.inr ⟨id, by simp_all [unbranch], hid, a, c, ha, hc, ?_⟩⟩
         show treeView t' = _
         rw [hv]
         rfl)

@[step]
theorem finish_solid_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (kind : tree.NodeKind)
    (start e : Usize) (hg : Good toks s) (hr : Room toks) (hse : start.val ≤ e.val)
    (he : e.val ≤ toks.val.length) :
    action.finish_solid s kind start e ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks start s' r ⦄ := by
  refine WP.spec_mono (finish_solid_range toks s kind start e hg hr) ?_
  rintro ⟨r, s'⟩ ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, ?_⟩
  rcases h4 with ⟨rfl, _⟩ | ⟨id, rfl, hid, a, c, _, _, hv⟩
  · trivial
  · have hl := congrArg (fun v : View => v.nodes.length) hv
    simp only [viewOf, treeView, View.push, List.length_append, List.length_singleton] at hl
    exact ⟨hse, he, by show id.val < s'.arena.nodes.val.length; rw [hid]; scalar_tac⟩

@[step]
theorem finish_if_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (head : compound.Branch) (orelse : Slice tree.NodeId) (e : Usize) (hg : Good toks s)
    (hr : Room toks) (hse : pos.val ≤ e.val) (he : e.val ≤ toks.val.length) :
    compound.finish_if s pos head orelse e ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold compound.finish_if
  auto_total

@[step]
theorem finish_while_total (toks : alloc.vec.Vec token.Token) (s : Parser) (pos : Usize)
    (head : compound.Branch) (orelse : Slice tree.NodeId) (e : Usize) (hg : Good toks s)
    (hr : Room toks) (hse : pos.val ≤ e.val) (he : e.val ≤ toks.val.length) :
    compound.finish_while s pos head orelse e ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold compound.finish_while
  auto_total

@[step]
theorem parse_function_def_stub_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) :
    definition.parse_function_def src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold definition.parse_function_def
  auto_total

@[step]
theorem parse_class_def_stub_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) :
    definition.parse_class_def src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold definition.parse_class_def
  auto_total

@[step]
theorem parse_with_stmt_stub_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) :
    compound.parse_with_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold compound.parse_with_stmt
  auto_total

@[step]
theorem parse_for_stmt_stub_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) :
    compound.parse_for_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold compound.parse_for_stmt
  auto_total

@[step]
theorem parse_try_stmt_stub_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) :
    compound.parse_try_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold compound.parse_try_stmt
  auto_total

@[step]
theorem parse_match_stmt_stub_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) :
    pattern.parse_match_stmt src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold pattern.parse_match_stmt
  auto_total

@[step]
theorem compound_function_def_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) :
    statement.compound_function_def src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold statement.compound_function_def
  auto_total

@[step]
theorem compound_class_def_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) :
    statement.compound_class_def src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold statement.compound_class_def
  auto_total

@[step]
theorem compound_with_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) :
    statement.compound_with src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold statement.compound_with
  auto_total

@[step]
theorem compound_for_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) :
    statement.compound_for src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold statement.compound_for
  auto_total

@[step]
theorem compound_try_total (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) :
    statement.compound_try src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold statement.compound_try
  auto_total

@[step]
theorem decorator_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hD : AllD toks b)
    (_hp : pos.val ≤ toks.val.length) :
    compound.decorator src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold compound.decorator
  auto_total

@[step]
theorem repeat_decorator_loop_total (toks : alloc.vec.Vec token.Token) (b : Usize)
    (src : Slice U8) (s : Parser) (q : Sequence) (hg : Good toks s) (hD : AllD toks b)
    (hr : Room toks) (hq : SeqOk toks q) :
    compound.repeat_decorator_loop src s b q ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      ∀ q', r = .Ok q' → SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
        q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ⦄ := by
  unfold compound.repeat_decorator_loop
  auto_total
termination_by Usize.max - q.«end».val
decreasing_by scalar_decr_tac

@[step]
theorem parse_decorators_total (toks : alloc.vec.Vec token.Token) (b : Usize) (src : Slice U8)
    (s : Parser) (pos : Usize) (hg : Good toks s) (hr : Room toks)
    (hp : pos.val ≤ toks.val.length) :
    compound.parse_decorators src s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitEnd toks pos r ⦄ := by
  unfold compound.parse_decorators compound.repeat_decorator
  step as ⟨r, hr0⟩
  cases r with
  | Ok v =>
    have hD : AllD toks v := allD toks hr v.val v rfl
    auto_list
  | Err e => auto_list

macro "close_end" : tactic => `(tactic| first
  | exact ⟨by assumption, by grow_chain, HitList.hitEnd (by assumption)⟩
  | (refine ⟨by assumption, by grow_chain, HitEnd.shift (by assumption) ?_⟩
     simp_all [unbranch]
     scalar_tac))

end seedbed_python.parser
