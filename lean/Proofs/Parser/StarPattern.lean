import Proofs.Parser.PatCapture
import Proofs.Parser.Prefix
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem match_star_means (l : View) (id : tree.NodeId) (nm range : text.TextRange)
    (hid : id.val = l.nodes.length) :
    Means (l.push ⟨.Pattern (.MatchStar (some nm)), range⟩) id
      (.matchStar (some (specSpan nm)) (specSpan range)) :=
  ⟨1, by simp [meaning, View.push, hid]⟩

theorem match_star_none_means (l : View) (id operand : tree.NodeId) (range : text.TextRange)
    (v : Spec.Node) (hid : id.val = l.nodes.length) (_ : Means l operand v) :
    Means (l.push ⟨.Pattern (.MatchStar none), range⟩) id (.matchStar none (specSpan range)) :=
  ⟨1, by simp [meaning, View.push, hid]⟩

def starCaptureBody : RuleFn := fun source state pos val => do
  let b ← parser.«at» state pos token.TokenKind.Star
  if b then
    let i ← pos + 1#usize
    let (r, state1) ← pattern.parse_pattern_capture_target source state i val
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none => do
        let r1 ← no_match tree.NodeId
        ok (r1, state1)
      | some target => do
        let i1 ← target.«end» - 1#usize
        let nm ← action.node_range state1 i1 target.«end»
        action.finish state1 (tree.NodeKind.Pattern (tree.Pattern.MatchStar (some nm))) pos
          target.«end»
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r1, state1)
  else do
    let r ← no_match tree.NodeId
    ok (r, state)

def starWildcardBody : RuleFn :=
  prefixFn .Star (fun _ => .Pattern (.MatchStar none)) pattern.parse_wildcard_pattern

def starPatternBody : RuleFn := orElse starCaptureBody starWildcardBody

theorem star_capture_eq : pattern.star_capture = starCaptureBody := by
  funext src s pos x
  unfold pattern.star_capture starCaptureBody
  rfl

theorem star_wildcard_eq : pattern.star_wildcard = starWildcardBody := by
  funext src s pos x
  unfold pattern.star_wildcard starWildcardBody prefixFn
  rfl

theorem star_pattern_raw_eq : pattern.star_pattern_raw = starPatternBody := by
  funext src s pos x
  unfold pattern.star_pattern_raw starPatternBody orElse
  rw [star_capture_eq, star_wildcard_eq]
  rfl

theorem parse_star_pattern_eq : pattern.parse_star_pattern = viaDescend (memoBody .StarPattern) := by
  funext src s pos x
  unfold pattern.parse_star_pattern viaDescend memoBody
  rfl

theorem star_pattern_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .StarPattern = pattern.star_pattern_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem star_pattern_body (st : Spec.Stubs) : (Spec.grammar st).body .star_pattern =
    .choice ([preAlt .Star .pattern_capture_target] ++ [preAlt .Star .wildcard_pattern]) := rfl

theorem star_pattern_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .star_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem star_capture_action (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q : Nat)
    (c : Spec.ExprContext) (nm : Spec.Span) (i : Nat) :
    (Spec.grammar st).action src toks .star_pattern p q
      (.alt 0 (.seq [.tok i, .val (.node (.name c nm))])) =
      .node (.matchStar (some nm) (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.starPatternAction]

theorem star_wildcard_action (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q i : Nat)
    (v : Spec.Value) :
    (Spec.grammar st).action src toks .star_pattern p q (.alt 1 (.seq [.tok i, .val v])) =
      .node (.matchStar none (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.starPatternAction]

theorem star_capture_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit .star_pattern seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src .pattern_capture_target pattern.parse_pattern_capture_target y) :
    AltSpec st toks src seeds pos starCaptureBody y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt .Star .pattern_capture_target)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .star_pattern pos.val nodes
        (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold starCaptureBody
  have hk : PrefixKind .Star := Or.inl rfl
  step with at_prefix_spec s pos .Star hk as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Star ht hlt hkk
    step as ⟨i1, hi1⟩
    step with hT seeds s i1 he (SeedsFit.later hfit (by scalar_tac)) hg
      (by rw [hi1]; exact next_lt_at he ht hlt hkk hk.ne_eof) hml hm hms as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    rw [hi1] at g6
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n
        (preAlt .Star .pattern_capture_target)) =
        fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1)
          .pattern_capture_target).bind (tailRes (fun tr => .seq [.tok pos.val, tr])) :=
      funext (fun n => preAlt_yes st _ _ pos.val n .Star .pattern_capture_target hk')
    have hA := agree_tail (k := fun tr => .seq [.tok pos.val, tr]) (Q' := fun _ _ => True)
      (agree_of_agrees (agrees_fuel_le st _ _ .pattern_capture_target _ _ hf _ g6)
        (Q := fun _ _ => True) (fun _ _ _ => trivial))
      (fun _ _ _ => trivial)
    rw [← hF] at hA
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err err =>
        simp only [unbranch] at hcf1
        subst hcf1
        step*
        subst_vars
        refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
        cases err <;> exact hA
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, hA⟩
      | some target =>
        simp only []
        obtain ⟨v1, hsa1, hmv1⟩ := g6
        obtain ⟨h31, h32, h33⟩ := g3
        obtain ⟨hend, hv⟩ := pt_inv st _ _ (pos.val + 1) target.«end».val v1 hsa1
        step as ⟨i2, hi2⟩
        have hi2' : i2.val = pos.val + 1 := by rw [hi2, hend]; simp
        have hpl1 : i2.val < s1.tokens.val.length := by
          rw [g1.1, hi2']
          rw [hend] at h32
          exact Nat.lt_of_succ_le h32
        step with node_range_exact s1 i2 target.«end» hpl1 (by rw [hi2', hend]) as ⟨nm, hnm⟩
        step with finish_range toks s1 (.Pattern (.MatchStar (some nm))) pos target.«end»
          g1 hr (by scalar_tac) h32 as ⟨r4, s4, f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
        · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
        · obtain ⟨hs0, hs1, hs2⟩ := g4
          have hrng : (s1.tokens.val[i2.val]'hpl1).range = (toks.val[pos.val + 1]'(by scalar_tac)).range := by
            simp only [g1.1, hi2']
          have hnm' : specSpan nm = Spec.tokSpan (specToks toks) (pos.val + 1) := by
            rw [tokSpan_spec toks (pos.val + 1) (by scalar_tac), hnm, hrng]
          refine ⟨f1, g2.trans f2, ⟨by scalar_tac, h32, by rw [viewOf_nodes hn]; simp [hid]⟩,
            ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow g5 f2.2, by rw [f3]; exact g7⟩,
            .seq [.tok pos.val, .val (.node v1)], ?_,
            .matchStar (some (Spec.tokSpan (specToks toks) (pos.val + 1)))
              (Spec.extra (specToks toks) pos.val target.«end».val), ?_, ?_⟩
          · rw [hF]
            exact eventually_bind (ev_run hsa1) (eventually_const (fun _ => rfl))
          · rw [hv]
            exact star_capture_action st _ _ _ _ _ _ _
          · rw [extra_range toks pos.val target.«end».val hpl hel hs0 hs2, hn, ← hnm']
            exact match_star_means (viewOf s1) id nm _ hid
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n =>
      preAlt_no st _ _ _ n .Star .pattern_capture_target
        (kindAt_of_not_at toks s pos.val .Star ht (fun h => hb (hbb.mpr h))))⟩

theorem star_wildcard_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat) (hf : f ≤ y.val / 2)
    (hfit : SeedsFit .star_pattern seeds pos.val) (he : EndsEof toks) (hr : Room toks)
    (hp : pos.val < toks.val.length)
    (hT : RuleSpec st toks src .wildcard_pattern pattern.parse_wildcard_pattern y) :
    AltSpec st toks src seeds pos starWildcardBody y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (preAlt .Star .wildcard_pattern)) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .star_pattern pos.val nodes
        (.alt 1 t) hit) :=
  prefix_alt st toks src seeds .star_pattern .wildcard_pattern 1 pattern.parse_wildcard_pattern .Star
    (fun _ => .Pattern (.MatchStar none)) (fun _ sp => .matchStar none sp) pos y f (Or.inl rfl)
    (fun l id operand range v hid hv => match_star_none_means l id operand range v hid hv)
    (fun q _ => star_wildcard_action st _ _ pos.val q _ _)
    hfit he hr hp hf hT

theorem star_pattern_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hC : RuleSpec st toks src .pattern_capture_target pattern.parse_pattern_capture_target x)
    (hW : RuleSpec st toks src .wildcard_pattern pattern.parse_wildcard_pattern x) :
    RawSpec st toks src .star_pattern pattern.star_pattern_raw x := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [star_pattern_raw_eq]
  unfold starPatternBody
  refine raw_of_alt st toks src seeds .star_pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (orElse_spec st toks src seeds pos x starCaptureBody _ _ _ ((x.val + 1) / 2 - 1) 0 _
      (cx_mono st (specSrc src) (specToks toks) pos.val (preAlt .Star .pattern_capture_target))
      (star_capture_alt st toks src seeds pos x _ (by scalar_tac) hfit he hr hp hC)
      (last_spec st toks src seeds pos x _ _ _ 1 _
        (star_wildcard_alt st toks src seeds pos x _ (by scalar_tac) hfit he hr hp hW)))
  rw [chain_run st _ _ .star_pattern pos.val [preAlt .Star .pattern_capture_target]
    (preAlt .Star .wildcard_pattern) (star_pattern_not_leftRec st) (star_pattern_body st) n]
  rfl

theorem parse_star_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hC : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .pattern_capture_target pattern.parse_pattern_capture_target c)
    (hW : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .wildcard_pattern pattern.parse_wildcard_pattern c) :
    RuleSpec st toks src .star_pattern pattern.parse_star_pattern b := by
  rw [parse_star_pattern_eq]
  exact memo_rule_step st toks src .StarPattern pattern.star_pattern_raw star_pattern_dispatch_eq b
    (fun c hc => star_pattern_raw_step st toks src hr c (hC c hc) (hW c hc))

end seedbed_python.parser
