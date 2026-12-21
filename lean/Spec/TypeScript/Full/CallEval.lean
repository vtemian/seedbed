import Spec.TypeScript.Full.ExpressionEval
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full

open Initial

theorem call_children (ctx : Context) (head : Node) (args : Delimited) :
    (Node.call ctx head args).children = head :: args.items.values := by
  simp [Node.call, Node.inContext, Node.children, Fields.children]

theorem call_spans (ctx : Context) (head : Node) (args : List Delimited) :
    (args.scanl (Node.call ctx) head).map Node.span =
      head.span :: args.map (fun a => ⟨head.span.start, a.span.stop⟩) := by
  induction args generalizing head with
  | nil => simp
  | cons a rest ih =>
    rw [List.scanl_cons, List.map_cons, ih, List.map_cons]
    rfl

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop d : Nat}
  {tr : Derivation} {args : Delimited}

private theorem paren_hit {kind : TokenKind} {t : Token}
    (hit : eval src call ctx pos (tok (r := .arguments) kind) = .hit t stop tr) :
    scan src pos .normal ctx.mode = .ok t ∧ t.kind = kind ∧ stop = t.span.stop ∧
      tr = { tokens := [t] } := by
  rw [tok, eval] at hit
  split at hit
  · contradiction
  next t hs =>
    split at hit
    next hk => cases hit; exact ⟨hs, hk.1, rfl, rfl⟩
    · contradiction

theorem arguments_hit (hit : eval src call ctx pos arguments = .hit args stop tr) :
    args.span.stop = stop ∧ ∃ left right inner,
      scan src pos .normal ctx.mode = .ok left ∧ left.kind = .leftParen ∧
      scan src args.items.span.stop .normal ctx.mode = .ok right ∧ right.kind = .rightParen ∧
      args.span = ⟨left.span.start, right.span.stop⟩ ∧ args.items.span.start = left.span.stop ∧
      eval src call ctx left.span.stop (.commaItems (r := .arguments) (.ref .argument) true true) =
        .hit args.items args.items.span.stop inner ∧
      tr.tokens = left :: (inner.tokens ++ [right]) := by
  obtain ⟨_, _, h, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨e, he, rfl⟩ := eval_map_hit.mp h
  obtain ⟨_, _, _, inner, _, hl, hi, hr, rfl⟩ := eval_delimited_hit.mp he
  obtain ⟨hs, hk, rfl, rfl⟩ := paren_hit hl
  obtain ⟨ht, hu, rfl, rfl⟩ := paren_hit hr
  have hm := (commaItems_span hi).1
  exact ⟨rfl, e.left, e.right, inner, hs, hk, by simpa [hm] using ht, hu, rfl,
    congrArg Span.start hm, by simpa [hm] using hi, rfl⟩

theorem callSuffix_hit
    (hit : eval src (run grammar src d) ctx pos callSuffix = .hit args stop tr) :
    args.span.stop = stop ∧ ∃ inner, run grammar src d .arguments ctx pos = .hit args stop inner ∧
      tr = { inner with marks := ⟨.left_hand_side, "call", pos, stop⟩ :: inner.marks } := by
  obtain ⟨_, inner, h, rfl⟩ := eval_tag_hit.mp hit
  rw [eval_ref] at h
  refine ⟨?_, inner, h, rfl⟩
  cases d with
  | zero => cases h
  | succ d => exact (arguments_hit (call := run grammar src d) h).1

theorem callSuffixes_order {xs : List Delimited}
    (steps : Repeated (fun p => eval src (run grammar src d) ctx p callSuffix) pos xs stop tr) :
    (∀ a ∈ xs, pos < a.span.stop ∧ a.span.stop ≤ stop) ∧
      xs.Pairwise (fun a b => a.span.stop < b.span.stop) := by
  induction steps with
  | stop => simp
  | @next p a q first xs last rest step lt tail ih =>
    obtain ⟨he, _⟩ := callSuffix_hit step
    have hq := Nat.le_trans (Nat.le_add_right q _) tail.bounds
    simp only [List.pairwise_cons, List.forall_mem_cons, he]
    exact ⟨⟨⟨lt, hq⟩, fun b hb => ⟨Nat.lt_trans lt (ih.1 b hb).1, (ih.1 b hb).2⟩⟩,
      fun b hb => (ih.1 b hb).1, ih.2⟩

theorem leftHandSide_hit {value : Node}
    (hit : run grammar src (d + 1) .left_hand_side ctx pos = .hit value stop tr) :
    ∃ head q first xs rest, eval src (run grammar src d) ctx pos leftHead = .hit head q first ∧
      Repeated (fun p => eval src (run grammar src d) ctx p callSuffix) q xs stop rest ∧
      value = xs.foldl (Node.call ctx) head ∧ tr = first.append rest := by
  change eval src (run grammar src d) ctx pos leftHandSide = _ at hit
  obtain ⟨⟨head, xs⟩, h, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨q, first, rest, hh, ht, rfl⟩ := eval_seq_hit.mp h
  exact ⟨head, q, first, xs, rest, hh, (eval_many_hit.mp ht).2, rfl, rfl⟩

end Spec.TypeScript.Full
