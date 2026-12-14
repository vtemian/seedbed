import Proofs.Parser.ImportFromFacts
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem from_finish_spec (toks : alloc.vec.Vec token.Token) (modf : Option text.TextRange) (s3 : Parser)
    (val3 : tree.NodeList) (count pos after : Usize) (hg : Good toks s3) (hr : Room toks)
    (hlt : pos.val < after.val) (hle : after.val ≤ toks.val.length) (hc : count.val ≤ U32.max) :
    fromFinish modf s3 val3 count pos after ⦃ r s' => Good toks s' ∧ Grow s3 s' ∧ s'.memo = s3.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, ∃ lv : U32, r = .Ok (some ⟨id, after⟩) ∧
        lv.val = count.val ∧ id.val = s3.arena.nodes.val.length ∧ ∃ h1 : pos.val < toks.val.length,
        ∃ h2 : after.val - 1 < toks.val.length,
        viewOf s' = (viewOf s3).push ⟨.Stmt (.ImportFrom modf val3 (some lv)),
          ⟨(toks.val[pos.val]).range.start, (toks.val[after.val - 1]).range.«end»⟩⟩) ⦄ := by
  unfold fromFinish
  step with level_of_ok count hc as ⟨r4, v, hr4, hv⟩
  subst hr4
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e => cases hcf
  | Continue val =>
    simp only [unbranch, core.result.Result.Ok.injEq] at hcf
    subst hcf
    step with finish_range toks s3 (.Stmt (.ImportFrom modf val3 (some v))) pos after hg hr hlt hle
      as ⟨r5, s5, f1, f2, f3, f4⟩
    refine ⟨f1, f2, f3, ?_⟩
    rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, h1, h2, hn⟩
    · exact Or.inl ⟨rfl, hlen⟩
    · exact Or.inr ⟨id, v, rfl, hv, hid, h1, h2, hn⟩

theorem import_from_means (l : View) (id : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
    (m : Option text.TextRange) (lv : U32)
    (ids : List tree.NodeId) (vs : List Spec.Node) (k : Nat) (hid : id.val = l.nodes.length)
    (hs : slice l.lists nl.start.val nl.len.val = some ids) (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Stmt (.ImportFrom m nl (some lv)), range⟩) id
      (.importFrom (m.map specSpan) vs lv.val (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.ImportFrom m nl (some lv)), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k)
      = some vs :=
    listMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Stmt (.ImportFrom m nl (some lv)), range⟩) k a) ids vs hm
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm']
  rfl

theorem import_from_act0 (st : Spec.Stubs) (toks : List Spec.Tok) (p q a b : Nat) (dots : List (Spec.PTree Spec.Value))
    (c : Spec.ExprContext) (msp : Spec.Span) (ns : List Spec.Node) :
    (Spec.grammar st).action src toks .import_from p q
      (.alt 0 (.seq [.tok a, .list dots, .val (.node (.name c msp)), .tok b, .val (.nodes ns)])) =
      .node (.importFrom (some msp) ns (Spec.dotCount dots) (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.importFromAction]

theorem import_from_act1 (st : Spec.Stubs) (toks : List Spec.Tok) (p q a b : Nat) (dots : List (Spec.PTree Spec.Value))
    (ns : List Spec.Node) :
    (Spec.grammar st).action src toks .import_from p q
      (.alt 1 (.seq [.tok a, .list dots, .tok b, .val (.nodes ns)])) =
      .node (.importFrom none ns (Spec.dotCount dots) (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.importFromAction]

def fromModAlt : Spec.Peg Spec.Rule :=
  .seq [.tok .KwFrom, .star (.choice [.tok .Dot, .tok .Ellipsis]), .ref .dotted_name, .tok .KwImport,
    .ref .import_from_targets]

def fromDotsAlt : Spec.Peg Spec.Rule :=
  .seq [.tok .KwFrom, .plus (.choice [.tok .Dot, .tok .Ellipsis]), .tok .KwImport, .ref .import_from_targets]

theorem import_from_body (st : Spec.Stubs) : (Spec.grammar st).body .import_from =
    .choice ([fromModAlt] ++ [fromDotsAlt]) := rfl

theorem import_from_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .import_from = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

end seedbed_python.parser
