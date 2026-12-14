import Proofs.Parser.SeedAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def attrTail : Hit tree.NodeId → RuleFn := fun left src s pos x => do
  let b ← parser.«at» s left.«end» token.TokenKind.Dot
  if b
  then
    let i ← left.«end» + 1#usize
    let b1 ← parser.«at» s i token.TokenKind.Name
    if b1
    then
      let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice token.Token) s.tokens i
      let i1 ← left.«end» + 2#usize
      parser.action.finish s (tree.NodeKind.Expr (tree.Expr.Attribute left.value t.range
        tree.ExprContext.Load)) pos i1
    else
      let r1 ← parser.no_match tree.NodeId
      ok (r1, s)
  else
    let r1 ← parser.no_match tree.NodeId
    ok (r1, s)

theorem parse_primary_eq : expression.parse_primary = parseLR .Primary := by
  funext src s pos x
  unfold expression.parse_primary parseLR
  rfl

theorem attribute_eq : expression.attribute = seedThen .Primary attrTail := by
  funext src s pos x
  unfold expression.attribute seedThen attrTail
  rw [parse_primary_eq]
  rfl

theorem attribute_means (l : View) (id left : tree.NodeId) (attr range : text.TextRange) (lv : Spec.Node)
    (hid : id.val = l.nodes.length) (hl : Means l left lv) :
    Means (l.push ⟨.Expr (.Attribute left attr .Load), range⟩) id
      (.attribute lv (specSpan attr) .Load (specSpan range)) := by
  obtain ⟨k, hk⟩ := hl
  refine ⟨k + 1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  rw [show meaning ⟨l.nodes ++ [⟨.Expr (.Attribute left attr .Load), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k left =
    some lv from meaning_le (View.Sub.push l _) k left lv hk]
  rfl

theorem tokspan_eq (toks : alloc.vec.Vec token.Token) (i : Nat) (hi : i < toks.val.length) :
    Spec.tokSpan (specToks toks) i = specSpan (toks.val[i]).range := by
  simp [Spec.tokSpan, specToks, specTok, specSpan, hi]

theorem action_attr (st : Spec.Stubs) (toks : List Spec.Tok) (p q k i : Nat) (a : Spec.Node) :
    (Spec.grammar st).action src toks .primary p q (.alt 0 (.seq [.val (.node a), .tok k, .tok i])) =
      .node (.attribute a (Spec.tokSpan toks i) .Load (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.primaryAction]

theorem attr_tail_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hr : Room toks) :
    TailSpec st toks src seeds pos x [.tok .Dot, .tok .Name] attrTail f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .primary pos.val nodes (.alt 0 t) hit) := by
  intro _ s left lv hg hml hm hms hmv hpq hqle hqlt hn0 hsol
  have ht := hg.1
  unfold attrTail
  step with at_kind_spec s left.«end» .Dot
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s left.«end».val .Dot ht hlt hk
    step as ⟨i, hi⟩
    step with at_kind_spec s i .Name
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb2, hbb2⟩
    split
    · rename_i hb2
      obtain ⟨hlt2, hk2⟩ := hbb2.mp hb2
      have hk2' := kindAt_of_at toks s i.val .Name ht hlt2 hk2
      step as ⟨t, htt⟩
      step as ⟨i1, hi1⟩
      have hlt' : pos.val < i1.val := by scalar_tac
      have hlt2' : i.val < toks.val.length := by rw [← ht]; exact hlt2
      have hle : i1.val ≤ toks.val.length := by scalar_tac
      step with finish_range toks s (.Expr (.Attribute left.value t.range .Load)) pos i1 hg hr hlt' hle
        as ⟨r3, s3, f1, f2, f3, f4⟩
      rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
      · exact ⟨f1, f2, trivial, trivial, trivial, hlen⟩
      · have hi1' : i1.val - 1 = i.val := by scalar_tac
        have hkn : (toks.val[i.val]'(by rw [← ht]; exact hlt2)).kind = .Name := by
          simp only [← ht]; exact hk2
        have hs2 : Spec.isLayoutKind (toks.val[i1.val - 1]).kind = false := by
          simp only [hi1']
          rw [hkn]
          rfl
        have hiq : i.val = left.«end».val + 1 := by scalar_tac
        have h1q : i1.val = left.«end».val + 1 + 1 := by scalar_tac
        have hF : ∀ n, SQ st (specSrc src) (specToks toks) n [.tok .Dot, .tok .Name] [.val (.node lv)]
            left.«end».val = some (.ok (.seq [.val (.node lv), .tok left.«end».val,
              .tok (left.«end».val + 1)]) i1.val) := by
          intro n
          rw [hiq] at hk2'
          simp only [SQ_tok, hk', hk2', ↓reduceIte, SQ_nil, h1q, List.cons_append, List.nil_append]
        have htr : t.range = (toks.val[i.val]'(by rw [← ht]; exact hlt2)).range := by
          rw [htt]; simp only [ht]
        refine ⟨f1, f2, ⟨by scalar_tac, hle, by rw [viewOf_nodes hn]; simp [hid]⟩,
          ⟨by scalar_tac, hel, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow hm f2.2, by rw [f3]; exact hms⟩,
          .seq [.val (.node lv), .tok left.«end».val, .tok (left.«end».val + 1)],
          eventually_const hF,
          ⟨.attribute lv (Spec.tokSpan (specToks toks) (left.«end».val + 1)) .Load
            (Spec.extra (specToks toks) pos.val i1.val), action_attr st _ _ _ _ _ _, ?_⟩⟩
        rw [extra_range toks pos.val i1.val hpl hel (by scalar_tac) hs2, ← hiq,
          tokspan_eq toks i.val hlt2', hn]
        rw [← htr]
        exact attribute_means (viewOf s) _ _ _ _ _ hid (hmv.grow (Grow.refl _).2)
    · rename_i hb2
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      have hn2 : Spec.kindAt (specToks toks) (left.«end».val + 1) ≠ some .Name := by
        rw [← hi]
        exact kindAt_of_not_at toks s _ _ ht (fun h => hb2 (hbb2.mpr h))
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
        simp only [SQ_tok, hk', hn2, ↓reduceIte])⟩
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    have hn1 : Spec.kindAt (specToks toks) left.«end».val ≠ some .Dot :=
      kindAt_of_not_at toks s _ _ ht (fun h => hb (hbb.mpr h))
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp only [SQ_tok, hn1, ↓reduceIte])⟩

end seedbed_python.parser
