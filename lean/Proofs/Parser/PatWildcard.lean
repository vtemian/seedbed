import Proofs.Parser.PatCaptureTargetStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem softAt_kind (src : List Nat) (toks : List Spec.Tok) (p : Nat) (w : List Nat)
    (h : Spec.softAt src toks p w = true) : Spec.kindAt toks p = some .Name := by
  unfold Spec.softAt at h
  cases hq : toks[p]? with
  | none => simp [hq] at h
  | some t =>
    simp only [hq, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [Spec.kindAt, hq, h.1.1.1]

theorem finish_at (toks : alloc.vec.Vec token.Token) (kind : tree.NodeKind) (mk : Spec.Span → Spec.Node)
    (hmean : ∀ (l : View) (id : tree.NodeId) (range : text.TextRange), id.val = l.nodes.length →
      Means (l.push ⟨kind, range⟩) id (mk (specSpan range)))
    (hr : Room toks) (s : Parser) (pos i : Usize) (hg : Good toks s) (hp : pos.val < toks.val.length)
    (hi : i.val = pos.val + 1) :
    action.finish s kind pos i ⦃ r s' => ProdPost toks mk pos hp s r s' ⦄ := by
  step with finish_range toks s kind pos i hg hr (by scalar_tac) (by scalar_tac) as ⟨r, s', f1, f2, f3, f4⟩
  rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, h1, h2, hv⟩
  · exact ⟨f1, f2, f3, Or.inl ⟨rfl, hlen⟩⟩
  · refine ⟨f1, f2, f3, Or.inr ⟨id, i, rfl, hi, ?_, ?_⟩⟩
    · rw [viewOf_nodes hv]
      simp [hid]
    · have hpi : i.val - 1 = pos.val := by scalar_tac
      have hrng : (⟨(toks.val[pos.val]).range.start, (toks.val[i.val - 1]).range.«end»⟩ : text.TextRange) =
          (toks.val[pos.val]).range := by
        simp only [hpi]
      rw [hrng] at hv
      rw [hv]
      exact hmean (viewOf s) id _ hid

theorem match_as_none_means (l : View) (id : tree.NodeId) (range : text.TextRange)
    (hid : id.val = l.nodes.length) :
    Means (l.push ⟨.Pattern (.MatchAs none none), range⟩) id (.matchAs none none (specSpan range)) :=
  ⟨1, by simp [meaning, View.push, hid, Option.mapM]⟩

def wildBody : RuleFn := fun source state pos _ => do
  let s ← lift (Array.to_slice (Array.make 1#usize [ 95#u8 ]))
  let b ← parser.at_soft_keyword source state pos s
  if b then
    let i ← pos + 1#usize
    let b1 ← parser.«at» state i token.TokenKind.Equal
    if b1 then
      let r1 ← no_match tree.NodeId
      ok (r1, state)
    else
      action.finish state (tree.NodeKind.Pattern (tree.Pattern.MatchAs none none)) pos i
  else
    let r1 ← no_match tree.NodeId
    ok (r1, state)

theorem parse_wildcard_pattern_eq : pattern.parse_wildcard_pattern = viaDescend wildBody := by
  funext src s pos x
  unfold pattern.parse_wildcard_pattern viaDescend wildBody
  rfl

section
variable (st : Spec.Stubs)

theorem wild_body : (Spec.grammar st).body .wildcard_pattern = .choice ([] ++ [wildAlt]) := rfl

theorem wild_leftRec : (Spec.grammar st).leftRec .wildcard_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem wild_action (src : List Nat) (toks : List Spec.Tok) (p q i : Nat) :
    (Spec.grammar st).action src toks .wildcard_pattern p q (.alt 0 (.seq [.tok i, .empty])) =
      .node (.matchAs none none (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.wildcardPatternAction]

end

theorem wild_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hr : Room toks) (hp : pos.val < toks.val.length) :
    AltSpec st toks src seeds pos wildBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n wildAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .wildcard_pattern pos.val nodes
        (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold wildBody
  step as ⟨w, hw⟩
  step with at_soft_keyword_iff toks src s pos w hg as ⟨b, hb⟩
  rw [us_word w hw] at hb
  split
  · rename_i hbt
    have hsoft := hb.mp hbt
    have hname := softAt_kind _ _ _ _ hsoft
    obtain ⟨hlt, hkk⟩ := kindAt_to_at toks s pos.val .Name ht hname
    have hkt : (toks.val[pos.val]).kind = .Name := by subst ht; exact hkk
    step as ⟨i, hi⟩
    have hi' : i.val = pos.val + 1 := by scalar_tac
    step with at_kind_spec s i .Equal (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
      as ⟨b1, hb1⟩
    split
    · rename_i hb1t
      obtain ⟨hlt1, hk1⟩ := hb1.mp hb1t
      have hk' := kindAt_of_at toks s i.val .Equal ht hlt1 hk1
      rw [hi'] at hk'
      step*
      subst_vars
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
        eventually_const (fun n => by simp [cx_wild, hsoft, hk'])⟩
    · rename_i hb1t
      have hk' := kindAt_of_not_at toks s i.val .Equal ht (fun h => hb1t (hb1.mpr h))
      rw [hi'] at hk'
      step with finish_at toks (tree.NodeKind.Pattern (tree.Pattern.MatchAs none none))
        (fun sp => .matchAs none none sp) match_as_none_means hr s pos i hg hp hi'
        as ⟨r, s1, p1, p2, p3, p4⟩
      rcases p4 with ⟨rfl, hbig⟩ | ⟨id, e, rfl, he, hid, hmv⟩
      · exact ⟨p1, p2, trivial, trivial, trivial, hbig⟩
      · have hme : e.val ≤ toks.val.length := by scalar_tac
        have hnl : Spec.isLayoutKind (toks.val[pos.val]).kind = false := by
          rw [hkt]; simp [Spec.isLayoutKind]
        refine ⟨p1, p2, ⟨by scalar_tac, hme, hid⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
          ⟨by rw [p3]; exact MemoCorrect.grow hm p2.2, by rw [p3]; exact hms⟩,
          .seq [.tok pos.val, .empty],
          eventually_const (fun n => by simp [cx_wild, hsoft, hk', he]), ?_⟩
        · have hpe : e.val - 1 = pos.val := by scalar_tac
          simp only [hpe]
          exact hnl
        · refine ⟨.matchAs none none (specSpan (toks.val[pos.val]).range), ?_, hmv⟩
          rw [wild_action, he, extra_tok toks pos.val hp hnl]
  · rename_i hbt
    have hsoft := soft_false toks src pos b hb hbt
    step*
    subst_vars
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
      eventually_const (fun n => by simp [cx_wild, hsoft])⟩

theorem wild_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) :
    RawSpec st toks src .wildcard_pattern wildBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .wildcard_pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _ (wild_alt st toks src seeds pos x _ hr hp))
  rw [chain_run st _ _ .wildcard_pattern pos.val [] wildAlt (wild_leftRec st) (wild_body st) n]
  rfl

theorem parse_wildcard_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks) :
    RuleSpec st toks src .wildcard_pattern pattern.parse_wildcard_pattern b := by
  rw [parse_wildcard_pattern_eq]
  exact desc_rule_step st toks src .wildcard_pattern wildBody b
    (fun c _ => wild_raw_step st toks src hr c)

end seedbed_python.parser
