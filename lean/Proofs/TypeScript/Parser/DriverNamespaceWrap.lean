import Proofs.TypeScript.Parser.DriverNamespaceParts
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.named_space

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
    {lead : Token × Full.Node} {names : List Full.Node} {first : Initial.Derivation}

private theorem Ready.loop_spec (h : Ready src s t head ctx lead names first)
    (u : full.Parser) (more : full.Extends t u) (tr : Initial.Derivation)
    (seen : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens)
    (child : full.Parsed) (body : Full.Node)
    (held : full.NodeRel (specSource src) u child body child.span.stop.val)
    (lo : head.pos.val ≤ child.span.stop.val) (i : Usize)
    (size : i.val ≤ head.names.val.length) {ids : List full.Parsed} {vs : List Full.Node}
    (xs : head.names.val.take i.val = ids) (parts : Parts (specSource src) t head.pos.val ids vs) :
    finish_loop u head.lead head.ns head.names child i ⦃ next out => Goal src s head (Initial.prependReply first
      (.hit (Full.namespaceRoot ctx head.ns lead.1.span.start lead.2 vs body)
        child.span.stop.val tr)) next out ⦄ := by
  induction parts generalizing u child body i with
  | empty =>
    have count := congrArg List.length xs
    rw [List.length_take, Nat.min_eq_left size, List.length_nil] at count
    have zero : i = 0#usize := by scalar_tac
    unfold finish_loop
    simp only [zero, ↓reduceIte, node_eq, Std.bind_ok, h.start.first]
    have hd := node_decoded head h.context u head.lead.ident lead.2
      (h.start.grow more).ident child body held head.lead.start
      (h.start.lo.trans (h.lo.trans lo)) false
    apply WP.spec_mono (publish_spec more.2.1 h.width hd (full.decodeNode_span hd))
    rintro ⟨step, out⟩ ⟨ext, same, (⟨rfl, size⟩ | ⟨p, rfl, result⟩)⟩
    · exact Delivers.done ⟨h.ext.trans (more.trans ext), Or.inl size⟩
    exact Delivers.done ⟨h.ext.trans (more.trans ext), _, _, _, rfl, ⟨p, rfl, result⟩,
      by simp [same, seen, h.tokens, Initial.Derivation.append]⟩
  | @add ids vs part value _ span ident order ih =>
    have count := congrArg List.length xs
    rw [List.length_take, Nat.min_eq_left size, List.length_append, List.length_singleton] at count
    have ne : i ≠ 0#usize := by scalar_tac
    unfold finish_loop
    rw [ite_eq_right ne]
    step as ⟨j, hj⟩
    have last : j.val + 1 = i.val := by scalar_tac
    have index : j.val < head.names.val.length := last.le.trans size
    rw [← last, List.take_add_one, List.getElem?_eq_getElem index] at xs
    have rev := congrArg List.reverse xs
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at rev
    obtain ⟨key, prior⟩ := List.cons.inj rev
    have prev : head.names.val.take j.val = ids := by
      simpa using congrArg List.reverse prior
    step as ⟨p, hp⟩
    have eq : p = part := hp.trans key
    subst p
    rw [node_eq, Std.bind_ok]
    have hd := node_decoded head h.context u part.id value (ident.grow more.2.2.1)
      child body held part.span.start (order.trans lo) true
    apply WP.spec_bind (push_spec more.2.1 h.width hd (full.decodeNode_span hd))
    rintro ⟨r, out⟩ ⟨ext, same, (⟨rfl, size⟩ | ⟨p, rfl, result⟩)⟩
    · simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      exact Delivers.done ⟨h.ext.trans (more.trans ext), Or.inl size⟩
    have endEq : child.span.stop.val = p.span.stop.val := result.1
    have valid : full.NodeRel (specSource src) out p
        (Full.Node.namespaceSegment ctx head.ns value body) p.span.stop.val := by
      rw [Full.Node.namespaceSegment, span]
      exact ⟨rfl, result.2⟩
    rw [endEq]
    simpa only [Full.namespaceRoot, List.foldr_append, List.foldr_cons, List.foldr_nil,
        Full.Node.namespaceSegment, Full.Node.moduleNode, Full.Node.span] using
      ih out (more.trans ext) (by rw [same, seen]) p _ valid (lo.trans endEq.le) j index.le prev

theorem Ready.finish_spec (h : Ready src s t head ctx lead names first)
    (u : full.Parser) (more : full.Extends t u) (tr : Initial.Derivation)
    (seen : u.log.tokens.map specToken = t.log.tokens.map specToken ++ tr.tokens)
    (child : full.Parsed) (body : Full.Node)
    (held : full.NodeRel (specSource src) u child body child.span.stop.val)
    (lo : head.pos.val ≤ child.span.stop.val) :
    finish u head child ⦃ next out => Goal src s head (Initial.prependReply first
      (.hit (Full.namespaceRoot ctx head.ns lead.1.span.start lead.2 names body)
        child.span.stop.val tr)) next out ⦄ := by
  unfold finish
  exact h.loop_spec u more tr seen child body held lo head.names.len (by simp) (by simp) h.parts

end seedbed_typescript.parser.driver.named_space
