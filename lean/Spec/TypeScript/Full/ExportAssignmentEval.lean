import Spec.TypeScript.Full.SignatureEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {tr : Derivation} {r : Rule}

private theorem exportMarker_hit {t : Token} (equals : Bool) (strict : ctx.flags.typeProbe = false)
    (hit : eval (owner := r) src call ctx pos (if equals then tok .equal else
      .map Prod.fst (.seq (typeKeyword .kwDefault) (.negative defaultFollow))) = .hit t stop tr) :
    scan src pos .normal ctx.mode = .ok t ∧ t.kind = (if equals then .equal else .kwDefault) ∧
      (equals = false → eval (owner := r) src call ctx t.span.stop (.look defaultFollow) = .fail .miss) ∧
      stop = t.span.stop ∧ tr = { tokens := [t] } := by
  cases equals with
  | true =>
    obtain ⟨hs, kind, rfl, rfl⟩ := normalToken_hit hit
    exact ⟨hs, kind, by simp, rfl, rfl⟩
  | false =>
    obtain ⟨⟨_, ⟨⟩⟩, hp, rfl⟩ := eval_map_hit.mp hit
    obtain ⟨_, _, extra, hk, hn, rfl⟩ := eval_seq_hit.mp hp
    obtain ⟨hs, kind, _, rfl, rfl⟩ := typeKeyword_hit strict hk
    obtain ⟨rfl, rfl⟩ : stop = t.span.stop ∧ extra = {} := by
      rw [eval_negative] at hn
      simp only [negativeReply] at hn
      split at hn <;> grind
    exact ⟨hs, kind, fun _ => (negative_iff _ _ _ _ _).mp hn, rfl, rfl⟩

theorem exportValue_hit {label : Alternative r} {equals : Bool} {node : Node}
    (strict : ctx.flags.typeProbe = false)
    (hit : eval src call ctx pos (exportValue label equals) = .hit node stop tr) :
    ∃ kw marker expr q term body last,
      scan src pos .normal ctx.mode = .ok kw ∧ kw.kind = .kwExport ∧
      scan src kw.span.stop .normal ctx.mode = .ok marker ∧
      marker.kind = (if equals then .equal else .kwDefault) ∧
      (equals = false → eval (owner := r) src call (ctx.enter .exportBody) marker.span.stop
        (.look defaultFollow) = .fail .miss) ∧
      call .assignment_expression ((ctx.enter .exportBody).enter .freshAssignment) marker.span.stop =
        .hit expr q body ∧
      call .terminator (ctx.enter .exportBody) q = .hit term stop last ∧
      node = Node.inContext ctx ⟨kw.span.start, stop⟩ .exportAssignment
        (.optionalMany none (.flag equals (.child expr .nil))) ∧
      node.children = [expr] ∧
      tr = ⟨kw :: marker :: (body.tokens ++ last.tokens), ⟨r, label.val, pos, stop⟩ ::
        (body.marks ++ last.marks)⟩ := by
  obtain ⟨_, _, hm, rfl⟩ := eval_tag_hit.mp hit
  obtain ⟨⟨kw, marker, expr, _⟩, hp, rfl⟩ := eval_mapWithContext_hit.mp hm
  obtain ⟨_, _, _, hk, ht, rfl⟩ := eval_seq_hit.mp hp
  obtain ⟨hs, kind, _, rfl, rfl⟩ := typeKeyword_hit strict hk
  rw [eval_within] at ht
  obtain ⟨_, _, _, hmarker, hr, rfl⟩ := eval_seq_hit.mp ht
  have localStrict : (ctx.enter .exportBody).flags.typeProbe = false := strict
  obtain ⟨scanMarker, token, disjoint, rfl, rfl⟩ := exportMarker_hit equals localStrict hmarker
  obtain ⟨q, body, last, hc, he, rfl⟩ := eval_seq_hit.mp hr
  obtain ⟨rfl, term, ending⟩ := checkedStop_hit localStrict he
  rw [eval_within, eval] at hc
  split at hc
  · have impossible := (eval_validate_hit.mp hc).2
    cases impossible
  · exact ⟨kw, marker, expr, q, term, body, last, hs, kind, scanMarker, token, disjoint,
      hc, ending, rfl, rfl, by simp [Derivation.append]⟩

end Spec.TypeScript.Full
