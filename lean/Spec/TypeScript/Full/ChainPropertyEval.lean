import Spec.TypeScript.Full.CallEval
import Spec.TypeScript.Full.LiteralEval

namespace Spec.TypeScript.Full

open Initial

variable {r : Rule} {src : Source} {call : Call Value} {ctx : Context} {pos stop : Nat}
  {t : Token} {name : Node} {tr : Derivation}

theorem chainProperty_result (first : Bool)
    (hs : scan src pos .normal ctx.mode = .ok t) (hw : propertyWord t = true)
    (hn : call .property_access ctx pos = .hit name stop tr) :
    eval src call ctx pos (chainProperty (r := r) first) =
      if name.kind == .privateIdentifier then .fail (.syntaxError pos)
      else .hit (.property name) stop tr := by
  cases first <;> by_cases hp : name.kind = .privateIdentifier <;>
    simp [chainProperty, requiredProperty, eval, hs, hw, hn, hp, Derivation.append]

theorem chainProperty_missing (first : Bool)
    (hs : scan src pos .normal ctx.mode = .ok t) (hw : propertyWord t = false)
    (he : first = true ∨ t.kind ≠ .eof) :
    eval src call ctx pos (chainProperty (r := r) first) = .fail (.syntaxError t.span.start) := by
  cases first <;> simp_all [chainProperty, requiredProperty, eval]

theorem chainProperty_private (first : Bool) (d : Nat)
    (hs : scan src pos .normal ctx.mode = .ok t) (hk : t.kind = .privateIdentifier)
    (ha : t.precedingLineBreak = true → ∃ next, scan src t.span.stop .normal ctx.mode = .ok next ∧
      (!next.precedingLineBreak && propertyWord next) = false) :
    eval src (run grammar src (d + 2)) ctx pos (chainProperty (r := r) first) =
      .fail (.syntaxError pos) := by
  have hp : run grammar src (d + 1) .private_name ctx pos =
      .hit (Node.inContext ctx t.span .privateIdentifier (.derived .nil)) t.span.stop
        ⟨[t], [⟨.private_name, "hash", pos, t.span.stop⟩]⟩ := by
    rw [run_private_name, hs, Leaf.read, ite_eq_left (show t.kind = privateLeaf.token from hk)]
    rfl
  have hn : run grammar src (d + 2) .property_access ctx pos =
      .hit (Node.inContext ctx t.span .privateIdentifier (.derived .nil)) t.span.stop
        ⟨[t], [⟨.property_access, "private", pos, t.span.stop⟩, ⟨.private_name, "hash", pos, t.span.stop⟩]⟩ := by
    change eval src (run grammar src (d + 1)) ctx pos propertyAccess = _
    rw [propertyAccess, eval_choice]
    have he : enabled .property_access ⟨"private", by decide⟩ ctx = true := rfl
    cases hb : t.precedingLineBreak with
    | false => simp [propertyPart, eval, hs, hp, hb, he, choiceReply, Derivation.append]
    | true =>
      obtain ⟨next, ht, hw⟩ := ha hb
      rw [propertyPart_result _ he hs (by rw [eval_ref]; exact hp) ht]
      simp [hb, hw, choiceReply]
  rw [chainProperty_result first hs (by simp [propertyWord, hk]) hn]
  rfl

theorem chainProperty_private_before {α : Type} {dot : Token} (first : Bool) (d : Nat)
    (tail : Body r α) (hd : scan src pos .normal ctx.mode = .ok dot)
    (hdot : dot.kind = if first then .questionDot else .dot)
    (hs : scan src dot.span.stop .normal ctx.mode = .ok t) (hk : t.kind = .privateIdentifier)
    (ha : t.precedingLineBreak = true → ∃ next, scan src t.span.stop .normal ctx.mode = .ok next ∧
      (!next.precedingLineBreak && propertyWord next) = false) :
    eval src (run grammar src (d + 2)) ctx pos
      (.seq (tok (if first then .questionDot else .dot)) (.seq (chainProperty first) tail)) =
      .fail (.syntaxError dot.span.stop) := by
  have hne : dot.kind ≠ .eof := by rw [hdot]; cases first <;> decide
  rw [eval, tok, eval, hd]
  simp only [ite_eq_left (And.intro hdot hne)]
  rw [eval, chainProperty_private first d hs hk ha]

end Spec.TypeScript.Full
