import Spec.TypeScript.Combinators
import Spec.TypeScript.Full.LiteralEval
import Spec.TypeScript.Full.NameEval

namespace Spec.TypeScript.Full

open Initial

variable {src : Source} {ctx : Context} {pos : Nat} {t : Token}

theorem run_property_name_word (d : Nat) (hs : scan src pos .normal ctx.mode = .ok t)
    (hw : propertyWord t = true) :
    run grammar src (d + 2) .property_name ctx pos =
      if t.kind = .privateIdentifier then
        .hit (Node.inContext ctx t.span .privateIdentifier (.derived .nil)) t.span.stop
          ⟨[t], [⟨.property_name, "private", pos, t.span.stop⟩,
            ⟨.private_name, "hash", pos, t.span.stop⟩]⟩
      else
        .hit (Node.inContext ctx t.span .identifier (.derived .nil)) t.span.stop
          ⟨[t], [⟨.property_name, "name", pos, t.span.stop⟩,
            ⟨.property_identifier, "name", pos, t.span.stop⟩]⟩ := by
  have active : ∀ x ∈ propertyLiterals, x.active ctx := by
    simp only [propertyLiterals, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) <;> exact ⟨rfl, by decide⟩
  have excluded : t.kind ∉ TokenKind.leftBracket :: propertyLiterals.map Leaf.token := by
    have reject : ∀ k ∈ TokenKind.leftBracket :: propertyLiterals.map Leaf.token,
        (k == .privateIdentifier || NameRole.property.accepts k) = false := by
      rw [propertyLiterals_tokens]
      decide +kernel
    intro mem
    exact Bool.false_ne_true ((reject t.kind mem).symm.trans hw)
  have literals : propertyLiterals.find? (fun x => t.kind == x.token) = none := by
    apply List.find?_eq_none.mpr
    intro x hx eq
    exact excluded (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hx, (beq_iff_eq.mp eq).symm⟩))
  have computed : run grammar src (d + 1) .computed_name ctx pos = .fail .miss := by
    have ne : t.kind ≠ .leftBracket := fun h => excluded (List.mem_cons.mpr (.inl h))
    have miss : eval src (run grammar src d) ctx pos (tok (r := .computed_name) .leftBracket) =
        .fail .miss := by simp [tok, eval, hs, ne]
    change eval src (run grammar src d) ctx pos computedName = _
    rw [computedName, eval_tag, ite_eq_left (by rfl), eval_mapWithContext, eval_delimited_missing_left miss]
    rfl
  change eval src (run grammar src (d + 1)) ctx pos propertyName = _
  simp only [propertyName, eval_leafChoices _ active hs, literals]
  rw [eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref, computed,
    eval_choice, eval_tag, ite_eq_left (by rfl), eval_ref, run_private_name, hs, Leaf.read]
  by_cases hk : t.kind = .privateIdentifier
  · rw [ite_eq_left (show t.kind = privateLeaf.token from hk), ite_eq_left hk]
    rfl
  · have accepted : NameRole.property.accepts t.kind = true := by simpa [propertyWord, hk] using hw
    rw [ite_eq_right (show t.kind ≠ privateLeaf.token from hk), ite_eq_right hk,
      eval_tag, ite_eq_left (by rfl), eval_ref, run_property_identifier, hs, nameReply, ite_eq_left accepted]
    rfl

theorem classModifiers_span (ctx : Context) (mods : Items Node) (first : Node)
    (head : mods.values.head? = some first) (kw : Token) (name : Option Node)
    (types : Option Delimited) (heritage : Option (Items Node)) (body : Delimited) :
    (declarationModifiers mods (Node.classHead ctx false kw name types heritage body)).span =
        ⟨first.span.start, body.span.stop⟩ ∧
      (classExpressionModifiers mods (Node.classHead ctx true kw name types heritage body)).span =
        ⟨first.span.start, body.span.stop⟩ := by
  have span : modifiedSpan mods ⟨kw.span.start, body.span.stop⟩ = ⟨first.span.start, body.span.stop⟩ := by
    simp [modifiedSpan, head]
  exact ⟨span, span⟩

end Spec.TypeScript.Full
