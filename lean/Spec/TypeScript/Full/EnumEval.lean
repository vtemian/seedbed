import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.Rules.Enum

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat} {tr : Derivation}

theorem enumMember_hit {value : Node}
    (hit : eval src call ctx pos enumMember = .hit value stop tr) :
    ∃ name init p first last,
      call .property_name ctx pos = .hit name p first ∧
      optReply p (call .initializer (ctx.enter .allowIn) p) = .hit init stop last ∧
      value = Node.inContext ctx ⟨name.span.start, stop⟩ .enumMember (.child name (.optional init .nil)) ∧
      value.span = ⟨name.span.start, stop⟩ ∧ value.flags = .ofContext ctx ∧
      value.children = name :: init.toList ∧
      tr = ⟨first.tokens ++ last.tokens,
        ⟨.enum_member, "named", pos, stop⟩ :: (first.marks ++ last.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨name, init, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨p, first, _, key, ht, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨_, last, _, hi, he, rfl⟩ := eval_seq_hit.mp ht
  rw [eval_here] at he
  cases he
  rw [eval_opt, eval_within, eval_ref] at hi
  exact ⟨name, init, p, first, last, key, hi, rfl, rfl, rfl,
    by simp [Node.inContext, Node.children, Fields.children], by simp [Derivation.append]⟩

theorem enumMembers_context {items : Items Node}
    (hit : eval src call ctx pos enumMembers = .hit items stop tr) :
    let inner := ctx.enter .type
    inner.flags = { ctx.flags with yieldContext := false, awaitContext := false } ∧
    eval src call inner pos (.commaItems (r := .enum_declaration) (.ref .enum_member) true true) =
      .hit items stop tr ∧
    eval src call ctx pos (.seq enumMembers .context) = .hit (items, ctx) stop tr := by
  refine ⟨rfl, ?_, eval_seq_hit.mpr ⟨stop, tr, {}, hit, rfl, by simp [Derivation.append]⟩⟩
  rw [enumMembers, eval_within] at hit
  exact hit

end Spec.TypeScript.Full
