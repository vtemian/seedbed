import Proofs.Parser.StringHelpers2
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

@[step]
theorem token_end_spec (s : Parser) (index : Usize) :
    string.token_end s index ⦃ _ => True ⦄ := by
  unfold string.token_end
  auto_str

@[step]
theorem last_token_end_spec (s : Parser) (e : Usize) :
    string.last_token_end s e ⦃ _ => True ⦄ := by
  unfold string.last_token_end
  auto_str

@[step]
theorem token_start_spec (s : Parser) (index : Usize) :
    string.token_start s index ⦃ _ => True ⦄ := by
  unfold string.token_start
  auto_str

@[step]
theorem stop_start_spec (s : Parser) (index : Usize) (debug : Bool) :
    string.stop_start s index debug ⦃ _ => True ⦄ := by
  unfold string.stop_start
  auto_str

@[step]
theorem next_found_spec (byte : U8) (next found : Usize) (in_comment : Bool) :
    string.next_found byte next found in_comment ⦃ _ => True ⦄ := by
  unfold string.next_found
  auto_str

@[step]
theorem next_in_comment_spec (byte : U8) (in_comment : Bool) :
    string.next_in_comment byte in_comment ⦃ _ => True ⦄ := by
  unfold string.next_in_comment
  auto_str

theorem continuation_end_loop_spec (source : Slice U8) (stop index found : Usize) (in_comment : Bool) :
    string.continuation_end_loop source stop index found in_comment ⦃ _ => True ⦄ := by
  unfold string.continuation_end_loop
  split
  · dsimp only
    split
    · have := Slice.len_val source
      step as ⟨b⟩
      step as ⟨i1, hi1⟩
      step as ⟨f⟩
      step as ⟨c⟩
      exact continuation_end_loop_spec source stop i1 f c
    · simp
  · simp
termination_by source.length - index.val
decreasing_by scalar_decr_tac

@[step]
theorem field_text_end_spec (source : Slice U8) (s : Parser) (value_end : Usize) (debug : Bool) :
    string.field_text_end source s value_end debug ⦃ _ => True ⦄ := by
  unfold string.field_text_end string.continuation_end
  step*
  exact continuation_end_loop_spec source _ _ _ _

@[step]
theorem pieces_added_spec (total extra : Usize) :
    string.pieces_added total extra ⦃ _ => True ⦄ := by
  unfold string.pieces_added
  auto_str

theorem piece_count_loop_spec (source : Slice U8) (e : Usize) (raw : Bool) (index : Usize)
    (named : Bool) (last start count : Usize) :
    string.piece_count_loop source e raw index named last start count ⦃ _ => True ⦄ := by
  unfold string.piece_count_loop
  split
  · rename_i hlt
    dsimp only
    split
    · rename_i hle
      step as ⟨scan, h1, h2⟩
      split
      · step as ⟨b⟩
        split
        · exact piece_count_loop_spec source e raw scan.index scan.named scan.last scan.last count
        · step as ⟨c⟩
          exact piece_count_loop_spec source e raw scan.index scan.named scan.last scan.last c
      · exact piece_count_loop_spec source e raw scan.index scan.named scan.last start count
    · simp
  · simp
termination_by e.val - index.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem piece_count_spec (source : Slice U8) (range : text.TextRange) (raw : Bool) :
    string.piece_count source range raw ⦃ _ => True ⦄ := by
  unfold string.piece_count
  step with piece_count_loop_spec source range.«end» raw range.start false range.start range.start 0#usize
  step*

theorem text_pieces_loop_spec (h32 : U32.max < Usize.max) (source : Slice U8) (s : Parser)
    (nodes : Slice tree.NodeId) (raw : Bool) (total index : Usize) :
    string.text_pieces_loop source s nodes raw total index ⦃ _ => True ⦄ := by
  unfold string.text_pieces_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨ni, hni⟩
    step as ⟨sh, hsh⟩
    cases sh with
    | Constant lit uni =>
      step as ⟨i1⟩
      step as ⟨t1⟩
      have := Slice.len_val nodes
      step as ⟨ix, hix⟩
      exact text_pieces_loop_spec h32 source s nodes raw t1 ix
    | Joined l => simp
    | Other => simp
  · simp
termination_by nodes.length - index.val
decreasing_by (have h := Slice.len_val nodes; scalar_decr_tac)

@[step]
theorem text_pieces_spec (h32 : U32.max < Usize.max) (source : Slice U8) (s : Parser)
    (nodes : Slice tree.NodeId) (raw : Bool) :
    string.text_pieces source s nodes raw ⦃ _ => True ⦄ := by
  unfold string.text_pieces
  exact text_pieces_loop_spec h32 source s nodes raw 0#usize 0#usize

@[step]
theorem template_list_spec (h32 : U32.max < Usize.max) (s : Parser) (id : tree.NodeId) :
    action.template_list s id ⦃ _ => True ⦄ := by
  unfold action.template_list
  step with widen_spec h32 as ⟨index, hi⟩
  split
  · simp
  · step as ⟨n, hn⟩
    rcases n with ⟨kind, range⟩
    cases kind <;> rename_i k <;> cases k <;> simp

theorem template_part_items_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (s : Parser) (items : alloc.vec.Vec string.Item) (part : tree.NodeId)
    (hg : Good toks s) (hi : items.val.length ≤ U32.max) :
    string.template_part_items s items part ⦃ r s' =>
      PostB toks s (fun v : alloc.vec.Vec string.Item => v.val.length ≤ U32.max) r s' ⦄ := by
  unfold string.template_part_items
  step as ⟨o⟩
  cases o with
  | none =>
    step as ⟨nodes, hn⟩
    step with room_for_spec h32 toks s part (alloc.vec.Vec.len items) (alloc.vec.Vec.len nodes) hg (by simp only [alloc.vec.Vec.len_val]; scalar_tac) as ⟨r, s1, h1, h2, h3, h4⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue u =>
      have hr : r = .Ok () := by simp [hcf, unbranch]
      have h4' := h4 hr
      simp at h4'
      step with nodes_items_spec h32 s1 items (alloc.vec.Vec.deref nodes) (by simp [alloc.vec.Vec.deref]; scalar_tac) as ⟨v, hv⟩
      simp only [PostB]
      refine ⟨h1, h2, fun _ h => (by cases h), fun w hw => ?_⟩
      cases hw
      simp [alloc.vec.Vec.deref] at hv
      scalar_tac
    | Break res => exact room_break toks s s1 _ r h1 h2 h3 res hcf
  | some l =>
    step as ⟨nodes, hn⟩
    have hnl : nodes.val.length ≤ U32.max := by
      rw [hn]
      simp only [List.length_take]
      scalar_tac
    step with room_for_spec h32 toks s part (alloc.vec.Vec.len items) (alloc.vec.Vec.len nodes) hg (by simp only [alloc.vec.Vec.len_val]; scalar_tac) as ⟨r, s1, h1, h2, h3, h4⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue u =>
      have hr : r = .Ok () := by simp [hcf, unbranch]
      have h4' := h4 hr
      simp at h4'
      step with nodes_items_spec h32 s1 items (alloc.vec.Vec.deref nodes) (by simp [alloc.vec.Vec.deref]; scalar_tac) as ⟨v, hv⟩
      simp only [PostB]
      refine ⟨h1, h2, fun _ h => (by cases h), fun w hw => ?_⟩
      cases hw
      simp [alloc.vec.Vec.deref] at hv
      scalar_tac
    | Break res => exact room_break toks s s1 _ r h1 h2 h3 res hcf

theorem template_items_loop_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (s : Parser) (parts : Slice tree.NodeId)
    (items : alloc.vec.Vec string.Item) (index : Usize) (hg : Good toks s)
    (hi : items.val.length ≤ U32.max) :
    string.template_items_loop s parts items index ⦃ r s' =>
      PostB toks s (fun v : alloc.vec.Vec string.Item => v.val.length ≤ U32.max) r s' ⦄ := by
  unfold string.template_items_loop
  dsimp only
  split
  · step as ⟨ni, hni⟩
    step with template_part_items_spec h32 toks s items ni hg hi as ⟨r, s1, h1, h2, h3, h4⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue val =>
      have hr : r = .Ok val := by simp [hcf, unbranch]
      have h4' := h4 val hr
      step as ⟨i1, hi1⟩
      step with template_items_loop_spec h32 toks s1 parts val i1 h1 h4' as ⟨r2, s2, k1, k2, k3, k4⟩
      exact ⟨k1, Grow.trans h2 k2, k3, k4⟩
    | Break res => exact room_break toks s s1 _ r h1 h2 h3 res hcf
  · simp only [WP.spec_ok, WP.uncurry', PostB]
    exact ⟨hg, Grow.refl _, fun _ h => (by cases h), fun v hv => (by cases hv; exact hi)⟩
termination_by parts.length - index.val
decreasing_by (have h := Slice.len_val parts; scalar_decr_tac)

@[step]
theorem template_items_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (s : Parser) (parts : Slice tree.NodeId) (hg : Good toks s) :
    string.template_items s parts ⦃ r s' =>
      PostB toks s (fun v : alloc.vec.Vec string.Item => v.val.length ≤ U32.max) r s' ⦄ := by
  unfold string.template_items
  exact template_items_loop_spec h32 toks s parts _ 0#usize hg (by simp)

@[step]
theorem concatenate_tstrings_spec (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (s : Parser) (parts : Slice tree.NodeId) (pos e : Usize)
    (hg : Good toks s) (hr : Room toks) (hpe : pos.val ≤ e.val) (he : e.val ≤ toks.val.length) :
    string.concatenate_tstrings s parts pos e ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks pos s' r ⦄ := by
  unfold string.concatenate_tstrings
  step*
  all_goals close_post

@[step]
theorem debug_pair_spec (toks : alloc.vec.Vec token.Token) (h32 : U32.max < Usize.max)
    (source : Slice U8) (s : Parser) (template : string.Template) (interpolation : tree.NodeId)
    (hg : Good toks s) (hr : Room toks) (hp : template.open.val < toks.val.length)
    (hc : template.close.val < toks.val.length) (hpc : template.open.val ≤ template.close.val) :
    string.debug_pair source s template interpolation ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks template.open s' r ⦄ := by
  unfold string.debug_pair
  auto_total

@[step]
theorem build_interpolation_spec (toks : alloc.vec.Vec token.Token) (h32 : U32.max < Usize.max)
    (source : Slice U8) (s : Parser) (template : string.Template)
    (hg : Good toks s) (hr : Room toks) (hp : template.open.val < toks.val.length)
    (hc : template.close.val < toks.val.length) (hpc : template.open.val ≤ template.close.val) :
    string.build_interpolation source s template ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      HitOk toks template.open s' r ⦄ := by
  unfold string.build_interpolation
  auto_total

end seedbed_python.parser
