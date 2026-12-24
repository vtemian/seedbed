import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.EvalPeek
import Spec.TypeScript.Full.ExpressionEval
import Spec.TypeScript.Full.Traversal

namespace Spec.TypeScript.Full

open Initial

theorem call_children (flags : Flags) (question : Option Node) (head : Node)
    (args : Items Node) (stop : Nat) :
    let target := head.callTarget question
    (Suffix.build flags question head ⟨.call args, stop⟩).children =
      target.1 :: (question.toList ++ target.2.toList.flatMap Items.values ++ args.values) := by
  simp [Suffix.build, Node.children, Fields.children]

theorem tagged_children (flags : Flags) (question : Option Node) (head template : Node) (stop : Nat) :
    let target := head.callTarget question
    (Suffix.build flags question head ⟨.tagged template, stop⟩).children =
      target.1 :: (question.toList ++ target.2.toList.flatMap Items.values ++ [template]) := by
  simp [Suffix.build, Node.children, Fields.children]

theorem instantiation_children (flags : Flags) (question : Option Node) (head : Node)
    (types : Items Node) (stop : Nat) :
    (Suffix.build flags question head ⟨.instantiation types, stop⟩).children =
      head :: types.values := by
  simp [Suffix.build, Node.children, Fields.children]

theorem genericCall_children (flags : Flags) (question : Option Node) (head : Node)
    (types args : Items Node) (stop : Nat) :
    (Suffix.build flags question head ⟨.genericCall types args, stop⟩).children =
      head :: (question.toList ++ types.values ++ args.values) := by
  simp [Suffix.build, Node.children, Fields.children]

theorem genericTagged_children (flags : Flags) (question : Option Node) (head : Node)
    (types : Items Node) (template : Node) (stop : Nat) :
    (Suffix.build flags question head ⟨.genericTagged types template, stop⟩).children =
      head :: (question.toList ++ types.values ++ [template]) := by
  simp [Suffix.build, Node.children, Fields.children]

theorem property_children (ctx : Context) (head name : Node) (stop : Nat) :
    (Suffix.apply ctx head ⟨.property name, stop⟩).children = [head, name] := by rfl

theorem element_children (ctx : Context) (head index : Node) (stop : Nat) :
    (Suffix.apply ctx head ⟨.element index, stop⟩).children = [head, index] := by rfl

theorem nonNull_children (ctx : Context) (head : Node) (stop : Nat) :
    (Suffix.apply ctx head ⟨.nonNull, stop⟩).children = [head] := by rfl

theorem Suffix.build_span (flags : Flags) (question : Option Node) (head : Node) (s : Suffix) :
    (Suffix.build flags question head s).span = ⟨head.span.start, s.stop⟩ := by
  obtain ⟨a, stop⟩ := s
  cases a <;> rfl

theorem Suffix.build_flags (flags : Flags) (question : Option Node) (head : Node) (s : Suffix) :
    (Suffix.build flags question head s).flags = flags := by
  obtain ⟨a, stop⟩ := s
  cases a <;> rfl

theorem Suffix.apply_span (ctx : Context) (head : Node) (s : Suffix) :
    (s.apply ctx head).span = ⟨head.span.start, s.stop⟩ :=
  Suffix.build_span _ _ _ _

theorem Suffix.steps (flags : Flags) (q : Option Node) (head : Node) (first : Suffix)
    (xs : List Suffix) :
    (xs.scanl (Suffix.build flags none) (Suffix.build flags q head first)).map
      (fun n => (n.span, n.flags)) =
      (first :: xs).map (fun s => (Span.mk head.span.start s.stop, flags)) := by
  induction xs generalizing q head first with
  | nil => simp [build_span, build_flags]
  | cons x xs ih =>
    rw [List.scanl_cons, List.map_cons, ih, build_span, build_flags]
    rfl

theorem applyChain_info (ctx : Context) (head : Node) (c : Chain Node) :
    (applyChain ctx head c).span =
      ⟨head.span.start, ((c.first :: c.rest).getLast (by simp)).stop⟩ ∧
      (applyChain ctx head c).flags = { Flags.ofContext ctx with optionalChain := true } := by
  have h := congrArg List.getLast? (Suffix.steps { Flags.ofContext ctx with optionalChain := true }
    (some c.questionDot) head c.first c.rest)
  rw [List.getLast?_map, List.getLast?_scanl, List.getLast?_map,
    List.getLast?_eq_some_getLast (by simp)] at h
  exact Prod.mk.inj (Option.some.inj h)

theorem access_spans (ctx : Context) (head : Node) (xs : List Suffix) :
    (xs.scanl (Suffix.apply ctx) head).map Node.span =
      head.span :: xs.map (fun s => ⟨head.span.start, s.stop⟩) := by
  induction xs generalizing head with
  | nil => simp
  | cons s rest ih =>
    rw [List.scanl_cons, List.map_cons, ih, List.map_cons, Suffix.apply_span]

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop d : Nat}
  {tr : Derivation} {args : Delimited}

theorem normalToken_hit {r : Rule} {kind : TokenKind} {t : Token}
    (hit : eval src call ctx pos (tok (r := r) kind) = .hit t stop tr) :
    scan src pos .normal ctx.mode = .ok t ∧ t.kind = kind ∧ stop = t.span.stop ∧
      tr = { tokens := [t] } := by
  rw [tok, eval] at hit
  split at hit
  · contradiction
  next t hs =>
    split at hit
    next hk => cases hit; exact ⟨hs, hk.1, rfl, rfl⟩
    · contradiction

theorem Read.normalToken_hit {src : Read.Input} {r : Rule} {kind : TokenKind} {t : Token}
    (hit : Doc.eval src.entry src.bytes call ctx pos (tok (r := r) kind) = .hit t stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = kind ∧ stop = t.span.stop ∧
      tr = { tokens := [t] } := by
  rw [tok, Doc.eval] at hit
  split at hit
  · contradiction
  next t hs =>
    split at hit
    next hk => cases hit; exact ⟨hs, hk.1, rfl, rfl⟩
    · contradiction

theorem requiredRight_hit {src : Read.Input} {r : Rule} {kind : TokenKind} {t : Token}
    (hit : Doc.eval src.entry src.bytes call ctx pos (requiredRight (r := r) kind) = .hit t stop tr) :
    Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t ∧ t.kind = kind ∧ stop = t.span.stop ∧
      tr = { tokens := [t] } := by
  obtain ⟨⟨_, _⟩, h, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, hv, ht, rfl⟩ := Doc.eval_seq_hit.mp h
  obtain ⟨_, rfl, rfl⟩ := Doc.peek_hit_iff.mp (Doc.eval_validate_hit.mp hv).1
  exact Read.normalToken_hit ht

theorem requiredRight_error {r : Rule} {kind : TokenKind} {t : Token}
    (hs : scan src pos .normal ctx.mode = .ok t) (hk : t.kind ≠ kind) :
    eval src call ctx pos (requiredRight (r := r) kind) = .fail (.syntaxError t.span.start) := by
  simp [requiredRight, eval, hs, hk]

theorem delimitedItems_hit {src : Read.Input} {r : Rule} (label : Alternative r) (item : Body r Node)
    (opener : TokenKind) (closer : Body r Token) {goal : Goal} {kind : TokenKind}
    (close_hit : ∀ {p t q trace}, Doc.eval src.entry src.bytes call ctx p closer = .hit t q trace →
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes p goal = .ok t ∧ t.kind = kind ∧ q = t.span.stop ∧ trace = { tokens := [t] })
    (hit : Doc.eval src.entry src.bytes call ctx pos (.tag label (.map (fun e => ⟨e.span, e.value⟩)
      (.delimited (tok opener) (.commaItems item true true) closer))) = .hit args stop tr) :
    args.span.stop = stop ∧ ∃ left right inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = opener ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes args.items.span.stop goal = .ok right ∧ right.kind = kind ∧
      args.span = ⟨left.span.start, right.span.stop⟩ ∧ args.items.span.start = left.span.stop ∧
      Doc.eval src.entry src.bytes call ctx left.span.stop (.commaItems item true true) =
        .hit args.items args.items.span.stop inner ∧
      tr = ⟨left :: (inner.tokens ++ [right]), ⟨r, label.val, pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, h, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨e, he, rfl⟩ := Doc.eval_map_hit.mp h
  obtain ⟨_, _, _, inner, _, hl, hi, hr, rfl⟩ := Doc.eval_delimited_hit.mp he
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit hl
  obtain ⟨ht, hu, rfl, rfl⟩ := close_hit hr
  have hm := (Doc.commaItems_span hi).1
  exact ⟨rfl, e.left, e.right, inner, hs, hk, by simpa [hm] using ht, hu, rfl, congrArg Span.start hm,
    by simpa [hm] using hi, by simp [Derivation.append]⟩

theorem arguments_hit {src : Read.Input} (hit : Doc.eval src.entry src.bytes call ctx pos arguments = .hit args stop tr) :
    args.span.stop = stop ∧ ∃ left right inner,
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .leftParen ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes args.items.span.stop .normal = .ok right ∧ right.kind = .rightParen ∧
      args.span = ⟨left.span.start, right.span.stop⟩ ∧ args.items.span.start = left.span.stop ∧
      Doc.eval src.entry src.bytes call ctx left.span.stop (.commaItems (r := .arguments) (.ref .argument) true true) =
        .hit args.items args.items.span.stop inner ∧
      tr.tokens = left :: (inner.tokens ++ [right]) := by
  obtain ⟨h, l, r, inner, hs, hk, ht, hu, ho, hp, hi, rfl⟩ :=
    delimitedItems_hit (r := .arguments) ⟨"parentheses", by decide⟩ (.ref .argument)
      .leftParen (tok .rightParen) Read.normalToken_hit hit
  exact ⟨h, l, r, inner, hs, hk, ht, hu, ho, hp, hi, rfl⟩

theorem propertyPart_result {part : Body .property_access Node} {name : Node} {t next : Token}
    (label : Alternative .property_access) (ha : enabled _ label ctx = true)
    (hs : scan src pos .normal ctx.mode = .ok t)
    (hn : eval src call ctx pos part = .hit name stop tr)
    (ht : scan src stop .normal ctx.mode = .ok next) :
    eval src call ctx pos (propertyPart label part) =
      if t.precedingLineBreak && !next.precedingLineBreak && propertyWord next then .fail .miss
      else .hit name stop { tr with marks := ⟨.property_access, label.val, pos, stop⟩ :: tr.marks } := by
  cases hb : t.precedingLineBreak <;> simp [propertyPart, eval, ha, hs, hn, ht, hb, Derivation.append]
  cases next.precedingLineBreak <;> cases propertyWord next <;> rfl

theorem elementAccess_hit {src : Read.Input} {index : Node}
    (hit : Doc.eval src.entry src.bytes call ctx pos elementAccess = .hit index stop tr) :
    ∃ left q right inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .leftBracket ∧
      call .expression (ctx.enter .allowIn) left.span.stop = .hit index q inner ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes q .normal = .ok right ∧ right.kind = .rightBracket ∧
      stop = right.span.stop ∧ tr = ⟨left :: (inner.tokens ++ [right]),
        ⟨.element_access, "brackets", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, h, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨e, he, rfl⟩ := Doc.eval_map_hit.mp h
  obtain ⟨_, q, _, inner, _, hl, hi, hr, rfl⟩ := Doc.eval_delimited_hit.mp he
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit hl
  obtain ⟨ht, hu, rfl, rfl⟩ := requiredRight_hit hr
  exact ⟨e.left, q, e.right, inner, hs, hk, hi, ht, hu, rfl, by simp [Derivation.append]⟩

theorem elementSuffix_decorator {r : Rule} (label : Alternative r) (hd : ctx.flags.decorator = true) :
    eval src call ctx pos (elementSuffix label) = .fail .miss := by
  rw [elementSuffix, eval_tag]
  split
  · simp [eval, hd, markReply]
  · rfl

theorem callSuffix_hit {src : Read.Input}
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos callSuffix = .hit args stop tr) :
    args.span.stop = stop ∧ ∃ inner, Read.run grammar src d .arguments ctx pos = .hit args stop inner ∧
      tr = { inner with marks := ⟨.left_hand_side, "call", pos, stop⟩ :: inner.marks } := by
  obtain ⟨_, inner, h, rfl⟩ := Doc.eval_tag_hit.mp hit
  rw [Doc.eval_ref] at h
  refine ⟨?_, inner, h, rfl⟩
  cases d with
  | zero => cases h
  | succ d => exact (arguments_hit (call := Read.run grammar src d) h).1

theorem takenSuffix_hit {src : Read.Input} {r : Rule} {action : Body r Access} {s : Suffix}
    (hit : Doc.eval src.entry src.bytes call ctx pos (takenSuffix action) = .hit s stop tr) :
    s.stop = stop ∧ Doc.eval src.entry src.bytes call ctx pos action = .hit s.access stop tr := by
  obtain ⟨⟨a, last⟩, h, rfl⟩ := Doc.eval_map_hit.mp hit
  obtain ⟨_, _, _, ha, he, rfl⟩ := Doc.eval_seq_hit.mp h
  rw [Doc.eval_here] at he
  cases he
  exact ⟨rfl, by simpa [Derivation.append] using ha⟩

theorem accessSuffixes_order {src : Read.Input} {r : Rule} {action : Body r Access} {xs : List Suffix}
    (steps : Repeated (fun p => Doc.eval src.entry src.bytes call ctx p (takenSuffix action)) pos xs stop tr) :
    (∀ a ∈ xs, pos < a.stop ∧ a.stop ≤ stop) ∧
      xs.Pairwise (fun a b => a.stop < b.stop) := by
  induction steps with
  | stop => simp
  | @next p a q first xs last rest step lt tail ih =>
    obtain ⟨he, _⟩ := takenSuffix_hit step
    have hq := Nat.le_trans (Nat.le_add_right q _) tail.bounds
    simp only [List.pairwise_cons, List.forall_mem_cons, he]
    exact ⟨⟨⟨lt, hq⟩, fun b hb => ⟨Nat.lt_trans lt (ih.1 b hb).1, (ih.1 b hb).2⟩⟩,
      fun b hb => (ih.1 b hb).1, ih.2⟩

theorem leftHandSide_hit {value : Node}
    (hit : run grammar src (d + 1) .left_hand_side ctx pos = .hit value stop tr) :
    ∃ head q first xs rest, eval src (run grammar src d) ctx pos leftHead = .hit head q first ∧
      Repeated (fun p => eval src (run grammar src d) ctx p accessGroup) q xs stop rest ∧
      value = xs.foldl (applyGroup ctx) head ∧ tr = first.append rest := by
  change eval src (run grammar src d) ctx pos leftHandSide = _ at hit
  obtain ⟨⟨head, xs⟩, h, rfl⟩ := eval_mapWithContext_hit.mp hit
  obtain ⟨q, first, rest, hh, ht, rfl⟩ := eval_seq_hit.mp h
  exact ⟨head, q, first, xs, rest, hh, (eval_many_hit.mp ht).2, rfl, rfl⟩

end Spec.TypeScript.Full
