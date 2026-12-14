import Proofs.Parser.StringHelpers
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

@[step]
theorem fold_items_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (items : Slice string.Item)
    (hg : Good toks s) (hr : Room toks) :
    string.fold_items s items ⦃ _ s' => Good toks s' ∧ Grow s s' ⦄ := by
  unfold string.fold_items
  exact fold_items_loop_spec toks s items (alloc.vec.Vec.new tree.NodeId) 0#usize hg hr (by simp)

def NodesIn (s : Parser) (l : List tree.NodeId) : Prop :=
  ∀ n ∈ l, n.val < s.arena.nodes.val.length

theorem NodesIn.mono {s s' : Parser} {l : List tree.NodeId} (h : NodesIn s l) (g : Grow s s') :
    NodesIn s' l :=
  fun n hn => Nat.lt_of_lt_of_le (h n hn) (grow_nodes_length g)

@[step]
theorem template_strings_spec (toks : alloc.vec.Vec token.Token) (source : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) :
    string.template_strings source s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold string.template_strings string.parse_tstring
  auto_total

@[step]
theorem parse_fstring_conversion_total (toks : alloc.vec.Vec token.Token) (source : Slice U8)
    (s : Parser) (pos b : Usize) (hg : Good toks s) (hr : Room toks) :
    string.parse_fstring_conversion source s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold string.parse_fstring_conversion
  auto_total

@[step]
theorem parse_string_total (toks : alloc.vec.Vec token.Token) (source : Slice U8) (s : Parser)
    (pos b : Usize) (hg : Good toks s) (hr : Room toks) :
    string.parse_string source s pos b ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ⦄ := by
  unfold string.parse_string
  auto_total

@[step]
theorem concatenate_constants_spec (toks : alloc.vec.Vec token.Token) (s : Parser)
    (parts : Slice tree.NodeId) (pos e : Usize) (hg : Good toks s) (hr : Room toks)
    (hn : NodesIn s parts.val) (_hl : 0 < parts.length) (hpe : pos.val ≤ e.val)
    (he : e.val ≤ toks.val.length) :
    string.concatenate_constants s parts pos e ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold string.concatenate_constants
  step*
  all_goals first
    | close_post
    | close_side
    | (refine ⟨hg, Grow.refl _, ?_⟩
       simp only [r_post, HitOk]
       exact ⟨hpe, he, hn _ (by rw [ni_post]; exact List.getElem_mem _)⟩)

@[step]
theorem build_field_spec (toks : alloc.vec.Vec token.Token) (h32 : U32.max < Usize.max)
    (source : Slice U8) (s : Parser) (pos close : Usize) (field : string.Field)
    (hg : Good toks s) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hc : close.val < toks.val.length) (hpc : pos.val ≤ close.val) :
    string.build_field source s pos close field ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold string.build_field
  auto_total

@[step]
theorem concatenate_strings_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (s : Parser) (parts : Slice tree.NodeId) (pos e : Usize)
    (hg : Good toks s) (hr : Room toks) (hn : NodesIn s parts.val) (hl : 0 < parts.length)
    (hpe : pos.val ≤ e.val) (he : e.val ≤ toks.val.length) :
    string.concatenate_strings source s parts pos e ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold string.concatenate_strings
  step*
  all_goals close_post

theorem NodesIn.push {s s' : Parser} {l : List tree.NodeId} {v : tree.NodeId} (h : NodesIn s l)
    (g : Grow s s') (hv : v.val < s'.arena.nodes.val.length) : NodesIn s' (l ++ [v]) := by
  intro n hn
  rcases List.mem_append.mp hn with h1 | h1
  · exact h.mono g n h1
  · rw [List.mem_singleton.mp h1]
    exact hv

def PartsPost (toks : alloc.vec.Vec token.Token) (s' : Parser) (q q' : Sequence) : Prop :=
  SeqOk toks q' ∧ q.«end».val ≤ q'.«end».val ∧
    q'.items.val.length + q.«end».val ≤ q'.«end».val + q.items.val.length ∧
    q.items.val.length ≤ q'.items.val.length ∧
    (q.«end».val < q'.«end».val → 0 < q'.items.val.length) ∧ NodesIn s' q'.items.val

theorem parts_refl {toks : alloc.vec.Vec token.Token} {s' : Parser} {q : Sequence}
    (hq : SeqOk toks q) (hn : NodesIn s' q.items.val) : PartsPost toks s' q q :=
  ⟨hq, Nat.le_refl _, Nat.add_comm _ _ ▸ Nat.le_refl _, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), hn⟩

theorem parts_trans {toks : alloc.vec.Vec token.Token} {s' : Parser} {q q1 q' : Sequence}
    (h1 : q.«end».val ≤ q1.«end».val) (h2 : q1.items.val.length + q.«end».val ≤ q1.«end».val + q.items.val.length)
    (h3 : q.items.val.length ≤ q1.items.val.length) (h4 : q.«end».val < q1.«end».val → 0 < q1.items.val.length)
    (h : PartsPost toks s' q1 q') : PartsPost toks s' q q' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨a1, by scalar_tac, by scalar_tac, by scalar_tac, ?_, a6⟩
  intro hlt
  rcases Nat.lt_or_ge q.«end».val q1.«end».val with hl | hl
  · have := h4 hl
    scalar_tac
  · exact a5 (by scalar_tac)

end seedbed_python.parser
