import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Fold
import Spec.TypeScript.Full.BlockEval
import Spec.TypeScript.Full.Rules.ClassElement
import Spec.TypeScript.Full.Rules.ClassStatic

namespace Spec.TypeScript.Full

open Initial

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {node : Node}

theorem staticBlock_hit (hit : Doc.eval src.entry src.bytes call ctx pos staticBlock = .hit node stop tr) :
    ∃ kw body inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok kw ∧ kw.kind = .kwStatic ∧
      call .block (ctx.enter .staticBlock) kw.span.stop = .hit body stop inner ∧
      node = Node.inContext ctx ⟨kw.span.start, body.span.stop⟩ .classStaticBlockDeclaration
        (.optionalMany none (.child body .nil)) ∧
      tr = ⟨kw :: inner.tokens, ⟨.static_block, "block", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨⟨⟩, kw, body⟩, hp, rfl⟩ := Doc.eval_mapWithContext_hit.mp hm
  obtain ⟨start, front, _, lead, tail, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨rfl, rfl⟩ : start = pos ∧ front = {} := by
    rw [Doc.eval_look] at lead
    simp only [lookReply] at lead
    split at lead <;> grind
  obtain ⟨_, _, inner, hk, hb, rfl⟩ := Doc.eval_seq_hit.mp tail
  obtain ⟨hs, kind, rfl, rfl⟩ := Read.normalToken_hit (Doc.eval_validate_hit.mp hk).1
  exact ⟨kw, body, inner, hs, kind, Doc.eval_cut_hit.mp hb, rfl, by simp [Derivation.append]⟩

theorem staticBlock_context {d : Nat}
    (hit : Doc.eval src.entry src.bytes (Read.run grammar src (d + 1)) ctx pos staticBlock = .hit node stop tr) :
    node.flags = Flags.ofContext ctx ∧ ∃ body, node.children = [body] ∧
      body.kind = .block ∧ body.flags = Flags.ofContext (ctx.enter .staticBlock) ∧
      body.flags.awaitContext = true ∧ body.flags.yieldContext = false := by
  obtain ⟨kw, body, inner, _, _, hb, rfl, _⟩ := staticBlock_hit hit
  change Doc.eval src.entry src.bytes (Read.run grammar src d) (ctx.enter .staticBlock) kw.span.stop block =
    .hit body stop inner at hb
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, shape, _⟩ := block_hit hb
  refine ⟨rfl, body, rfl, ?_⟩
  rw [shape]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem classBody_hit {body : Delimited}
    (hit : Doc.eval src.entry src.bytes call ctx pos classBody = .hit body stop tr) :
    ∃ left right inner, Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok left ∧ left.kind = .leftBrace ∧
      Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes body.items.span.stop .normal = .ok right ∧ right.kind = .rightBrace ∧
      body.span = ⟨left.span.start, right.span.stop⟩ ∧ stop = right.span.stop ∧
      body.items.span.start = left.span.stop ∧ body.items.trailingComma = false ∧
      left.span.stop + body.items.values.length ≤ body.items.span.stop ∧
      Repeated (call .class_element ctx) left.span.stop body.items.values body.items.span.stop inner ∧
      call .class_element ctx body.items.span.stop = .fail .miss ∧
      tr = ⟨left :: (inner.tokens ++ [right]), ⟨.class_body, "braces", pos, stop⟩ :: inner.marks⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := Doc.eval_tag_hit.mp hit
  obtain ⟨⟨left, items, right⟩, he, rfl⟩ := Doc.eval_map_hit.mp hm
  obtain ⟨_, _, _, _, _, hl, hi, hr, rfl⟩ := Doc.eval_delimited_hit.mp he
  dsimp only at hl hi hr
  obtain ⟨hs, hk, rfl, rfl⟩ := Read.normalToken_hit hl
  obtain ⟨ht, hu, rfl, rfl⟩ := requiredRight_hit hr
  obtain ⟨⟨_, values, _⟩, hp, shape⟩ := Doc.eval_map_hit.mp hi
  change items = _ at shape
  obtain ⟨_, _, _, ha, tail, rfl⟩ := Doc.eval_seq_hit.mp hp
  obtain ⟨_, inner, _, hv, hb, rfl⟩ := Doc.eval_seq_hit.mp tail
  rw [Doc.eval_here] at ha hb
  cases ha
  cases hb
  subst items
  have steps := (Doc.eval_many_hit.mp hv).2
  exact ⟨left, right, inner, hs, hk, ht, hu, rfl, rfl, rfl, rfl, steps.bounds, steps,
    steps.last_miss, by simp [Derivation.append]⟩

end Spec.TypeScript.Full
