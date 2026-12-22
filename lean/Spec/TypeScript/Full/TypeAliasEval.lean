import Spec.TypeScript.Full.KeywordTypeEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {t next : Token}

private theorem intrinsicChoice (hs : scan src pos .normal ctx.mode = .ok t)
    (hk : t.kind = .kwIntrinsic) (hn : scan src t.span.stop .normal ctx.mode = .ok next) :
    eval src call ctx pos typeAliasBody =
      choiceReply (if next.kind = .dot then .fail .miss
        else if !ctx.flags.typeProbe && (t.flags.fixed || t.flags.braced) then
          .fail (.syntaxError t.span.start)
        else .hit (Node.inContext ctx t.span .intrinsicKeyword .nil) t.span.stop
          ⟨[t], [⟨.type_alias_body, "intrinsic", pos, t.span.stop⟩]⟩)
        (markReply .type_alias_body "type" pos (call .type ctx pos)) := by
  dsimp only [typeAliasBody]
  rw [eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref, typeKeywordLeaf_result _ ⟨rfl, by decide⟩ hs]
  simp [hk, Leaf.keywordReply, hn, Leaf.hit]

theorem typeAliasBody_intrinsic (hs : scan src pos .normal ctx.mode = .ok t)
    (hk : t.kind = .kwIntrinsic) (hn : scan src t.span.stop .normal ctx.mode = .ok next)
    (hd : next.kind ≠ .dot) (plain : t.flags = .plain) :
    eval src call ctx pos typeAliasBody =
      .hit (Node.inContext ctx t.span .intrinsicKeyword .nil) t.span.stop
        ⟨[t], [⟨.type_alias_body, "intrinsic", pos, t.span.stop⟩]⟩ := by
  rw [intrinsicChoice hs hk hn]
  simp [hd, plain, TokenFlags.plain, choiceReply]

theorem typeAliasBody_dotted (hs : scan src pos .normal ctx.mode = .ok t)
    (hk : t.kind = .kwIntrinsic) (hn : scan src t.span.stop .normal ctx.mode = .ok next)
    (hd : next.kind = .dot) :
    eval src call ctx pos typeAliasBody = markReply .type_alias_body "type" pos (call .type ctx pos) := by
  rw [intrinsicChoice hs hk hn]
  simp [hd, choiceReply]

theorem typeAliasBody_escaped (hs : scan src pos .normal ctx.mode = .ok t)
    (hk : t.kind = .kwIntrinsic) (hn : scan src t.span.stop .normal ctx.mode = .ok next)
    (hd : next.kind ≠ .dot) (strict : ctx.flags.typeProbe = false)
    (escaped : t.flags.fixed = true ∨ t.flags.braced = true) :
    eval src call ctx pos typeAliasBody = .fail (.syntaxError t.span.start) := by
  rw [intrinsicChoice hs hk hn]
  simp [hd, strict, escaped, choiceReply]

end Spec.TypeScript.Full
