import Proofs.Parser.TypeParamCall
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem type_param_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q i : Nat)
    (ob od : Spec.PTree Spec.Value) :
    (Spec.grammar st).action src toks .type_param p q (.alt 0 (.seq [.tok i, ob, od])) =
      .node (.typeVar (Spec.tokSpan toks i) (Spec.optNode ob) (Spec.optNode od) (Spec.extra toks p q)) ∧
    (∀ j, (Spec.grammar st).action src toks .type_param p q (.alt 1 (.seq [.tok j, .tok i, od])) =
      .node (.typeVarTuple (Spec.tokSpan toks i) (Spec.optNode od) (Spec.extra toks p q))) ∧
    (∀ j, (Spec.grammar st).action src toks .type_param p q (.alt 2 (.seq [.tok j, .tok i, od])) =
      .node (.paramSpec (Spec.tokSpan toks i) (Spec.optNode od) (Spec.extra toks p q))) := by
  refine ⟨?_, fun j => ?_, fun j => ?_⟩
  all_goals simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.typeParamAction]

theorem tp_finish (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos e : Usize) (f : Nat) (hr : Room toks) (s s2 : Parser)
    (kind : tree.NodeKind) (k : Nat) (nvf : Spec.Span → Spec.Node)
    (F : Nat → Option (Spec.Res Spec.Value)) (t : Spec.PTree Spec.Value)
    (hg2 : Good toks s2) (hgr : Grow s s2)
    (hmem : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val)
    (hms : MemoSolid toks s2.memo.val)
    (hlt : pos.val < e.val) (hle : e.val ≤ toks.val.length) (hel : e.val - 1 < toks.val.length)
    (hsol : Spec.isLayoutKind (toks.val[e.val - 1]).kind = false)
    (hmeans : ∀ id range, id.val = (viewOf s2).nodes.length →
      Means ((viewOf s2).push ⟨kind, range⟩) id (nvf (specSpan range)))
    (hev : Eventually F (.ok t e.val))
    (hact : (Spec.grammar st).action (specSrc src) (specToks toks) .type_param pos.val e.val
      (.alt k t) = .node (nvf (Spec.extra (specToks toks) pos.val e.val))) :
    action.finish s2 kind pos e ⦃ r4 s4 => AltPost st toks src seeds pos F f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .type_param pos.val nodes (.alt k t) hit)
      s r4 s4 ⦄ := by
  have hpl : pos.val < toks.val.length := by scalar_tac
  step with finish_range toks s2 kind pos e hg2 hr hlt hle as ⟨r4, s4, f1, f2, f3, f4⟩
  rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl', hel', hn⟩
  · exact ⟨f1, hgr.trans f2, trivial, trivial, trivial, hlen⟩
  · refine ⟨f1, hgr.trans f2, ⟨by scalar_tac, hle, by rw [viewOf_nodes hn]; simp [hid]⟩,
      ⟨by scalar_tac, hel, hsol⟩,
      ⟨by rw [f3]; exact MemoCorrect.grow hmem f2.2, by rw [f3]; exact hms⟩,
      t, hev, ⟨nvf (Spec.extra (specToks toks) pos.val e.val), hact, ?_⟩⟩
    rw [extra_range toks pos.val e.val hpl hel (by scalar_tac) hsol, hn]
    exact hmeans id _ hid

end seedbed_python.parser
