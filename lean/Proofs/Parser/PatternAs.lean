import Proofs.Parser.PatternAlt
import Proofs.Parser.ImportDottedName
import Proofs.Parser.KvPair
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem match_as_means (l : View) (id inner : tree.NodeId) (nm range : text.TextRange) (pv : Spec.Node)
    (hid : id.val = l.nodes.length) (hv : Means l inner pv) :
    Means (l.push ⟨.Pattern (.MatchAs (some inner) (some nm)), range⟩) id
      (.matchAs (some pv) (some (specSpan nm)) (specSpan range)) := by
  obtain ⟨k, hk⟩ := hv
  refine ⟨k + 1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  have h1 : meaning ⟨l.nodes ++ [⟨.Pattern (.MatchAs (some inner) (some nm)), range⟩], l.lists, l.ops,
    l.olists, l.ids⟩ k inner = some pv := meaning_le (View.Sub.push l _) k inner pv hk
  simp only [Option.mapM, h1]
  rfl

theorem pe_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (e : error.ParseError)
    (a : Agrees st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    Agree (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q N).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) f Q nodes.Big (.Err e) := by
  cases e with
  | InvalidSyntax o =>
    exact eventually_bind (ev_run a) (eventually_const (fun n => by simp [kont, resOf]))
  | TooDeep o =>
    show (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] q N).bind _ = none
    rw [run_none_of_parseRule (parseRule_none_le st _ _ hf a)]
    rfl
  | TooLarge => exact a

def asPatternBody : RuleFn := fun source state pos val => do
  let (r1, state1) ← pattern.parse_or_pattern source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none =>
      let r2 ← parser.no_match tree.NodeId
      ok (r2, state1)
    | some inner =>
      let b ← parser.«at» state1 inner.«end» token.TokenKind.KwAs
      if b
      then
        let i ← inner.«end» + 1#usize
        let (r2, state2) ← pattern.parse_pattern_capture_target source state1 i val
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          match val2 with
          | none =>
            let r3 ← parser.no_match tree.NodeId
            ok (r3, state2)
          | some target =>
            let i1 ← target.«end» - 1#usize
            let nm ← action.node_range state2 i1 target.«end»
            action.finish state2 (tree.NodeKind.Pattern (tree.Pattern.MatchAs (some inner.value) (some nm)))
              pos target.«end»
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
          ok (r3, state2)
      else
        let r2 ← parser.no_match tree.NodeId
        ok (r2, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_as_pattern_eq : pattern.parse_as_pattern = viaDescend asPatternBody := by
  funext src s pos x
  unfold pattern.parse_as_pattern viaDescend asPatternBody
  rfl

def asPatAlt : Spec.Peg Spec.Rule := .seq [.ref .or_pattern, .tok .KwAs, .ref .pattern_capture_target]

theorem as_pattern_body (st : Spec.Stubs) : (Spec.grammar st).body .as_pattern =
    .choice ([] ++ [asPatAlt]) := rfl

theorem as_pattern_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .as_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem as_pattern_action (st : Spec.Stubs) (toks : List Spec.Tok) (p q c : Nat) (a b : Spec.Node) :
    (Spec.grammar st).action src toks .as_pattern p q (.alt 0 (.seq [.val (.node a), .tok c, .val (.node b)])) =
      .node (.matchAs (some a) (some (Spec.tokSpan toks (q - 1))) (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.asPatternAction]

theorem as_second (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n q : Nat)
    (t : Spec.PTree Spec.Value) (hk : Spec.kindAt toks q = some .KwAs) :
    SQ st src toks n [.tok .KwAs, .ref .pattern_capture_target] ([] ++ [t]) q =
      (Spec.run (Spec.grammar st) src toks n [] (q + 1) .pattern_capture_target).bind
        (kont st src toks n [] ([] ++ [t] ++ [.tok q])) := by
  rw [SQ_tok]
  simp only [hk, ↓reduceIte]
  rw [SQ_ref]

theorem as_pattern_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .as_pattern seeds pos.val)
    (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length)
    (hO : RuleSpec st toks src .or_pattern pattern.parse_or_pattern x)
    (hT : RuleSpec st toks src .pattern_capture_target pattern.parse_pattern_capture_target x) :
    AltSpec st toks src seeds pos asPatternBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n asPatAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .as_pattern pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n asPatAlt) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .or_pattern).bind
        (kont st (specSrc src) (specToks toks) n [.tok .KwAs, .ref .pattern_capture_target] []) := by
    funext n
    show SQ st _ _ n _ [] pos.val = _
    rw [SQ_ref]
  rw [hF]
  unfold asPatternBody
  step with hO seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  step as ⟨cf1, hcf1⟩
  cases cf1 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err err =>
      simp only [unbranch] at hcf1
      subst hcf1
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨g1, g2, trivial, trivial, trivial, pe_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none st toks src _ _ _ _ g6⟩
    | some inner =>
      simp only []
      obtain ⟨v1, hsa1, hmv1⟩ := g6
      obtain ⟨h31, h32, h33⟩ := g3
      step with at_kind_spec s1 inner.«end» .KwAs
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
      split
      · rename_i hbb1
        obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
        have hk1' := kindAt_of_at toks s1 inner.«end».val .KwAs g1.1 hlt1 hk1
        have hnext := next_lt_at he g1.1 hlt1 hk1 (by simp)
        step as ⟨i, hi⟩
        have hi' : i.val = inner.«end».val + 1 := hi
        have hsec : ∀ n, kont st (specSrc src) (specToks toks) n [.tok .KwAs, .ref .pattern_capture_target] []
            (resOf (.matched (.node v1) inner.«end».val)) =
            (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (inner.«end».val + 1)
              .pattern_capture_target).bind
              (kont st (specSrc src) (specToks toks) n [] ([] ++ [.val (.node v1)] ++ [.tok inner.«end».val])) :=
          fun n => as_second st _ _ n _ _ hk1'
        step with hT seeds s1 i he (SeedsFit.later hfit (by rw [hi']; scalar_tac)) g1
          (by rw [hi']; exact hnext) (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, h2⟩
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h2
        rw [hi'] at c6
        step as ⟨cf2, hcf2⟩
        cases cf2 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err err =>
            simp only [unbranch] at hcf2
            subst hcf2
            step*
            obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
            refine ⟨c1, g2.trans c2, trivial, trivial, trivial, ?_⟩
            refine agree_bind (run_mono_fn st _ _ _ _) (ev_run hsa1) ?_
            simp only [funext hsec]
            exact pe_err st toks src _ _ _ _ hf _ _ _ _ c6
        | Continue val2 =>
          simp only [unbranch] at hcf2
          subst hcf2
          cases val2 with
          | none =>
            simp only []
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
            refine ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩, ?_⟩
            exact eventually_bind (ev_run hsa1) (by
              simp only [funext hsec]
              exact lc_none st toks src _ _ _ _ c6)
          | some target =>
            simp only []
            obtain ⟨v2, hsa2, hmv2⟩ := c6
            obtain ⟨d1, d2, d3⟩ := c3
            have hlt2 : inner.«end».val + 1 < target.«end».val :=
              specAns_adv st _ _ .pattern_capture_target _ target.«end».val _ (by decide)
                (by rw [specToks_length]; exact Nat.le_of_lt (by rw [← hi']; exact (by scalar_tac)))
                hsa2
            step as ⟨i1, hi1⟩
            step with node_range_range toks s2 i1 target.«end» c1 (by scalar_tac) d2 as ⟨nm, h1', h2', hnm⟩
            step with finish_range toks s2 (.Pattern (.MatchAs (some inner.value) (some nm))) pos target.«end»
              c1 hr (by scalar_tac) d2 as ⟨r4, s4, f1, f2, f3, f4⟩
            have hev : Eventually (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val
                .or_pattern).bind (kont st (specSrc src) (specToks toks) n
                  [.tok .KwAs, .ref .pattern_capture_target] []))
                (.ok (.seq [.val (.node v1), .tok inner.«end».val, .val (.node v2)]) target.«end».val) :=
              eventually_bind (ev_run hsa1) (by
                simp only [funext hsec]
                exact eventually_bind (ev_run hsa2) (eventually_const (fun n => by simp [kont, resOf, SQ_nil])))
            rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
            · exact ⟨f1, g2.trans (c2.trans f2), trivial, trivial, trivial, hlen⟩
            · obtain ⟨hs0, hs1, hs2⟩ := c4
              have hi1' : i1.val = target.«end».val - 1 := hi1
              have hnm' : specSpan nm = Spec.tokSpan (specToks toks) (target.«end».val - 1) := by
                rw [tokspan_eq toks _ hel, hnm]
                simp [specSpan, hi1']
              refine ⟨f1, g2.trans (c2.trans f2), ⟨by scalar_tac, d2, by rw [viewOf_nodes hn]; simp [hid]⟩,
                ⟨hs0, hs1, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow c5 f2.2, by rw [f3]; exact c7⟩,
                .seq [.val (.node v1), .tok inner.«end».val, .val (.node v2)], hev,
                .matchAs (some v1) (some (Spec.tokSpan (specToks toks) (target.«end».val - 1)))
                  (Spec.extra (specToks toks) pos.val target.«end».val),
                as_pattern_action st _ _ _ _ _ _, ?_⟩
              rw [extra_range toks pos.val target.«end».val hp hel hs0 hs2, hn, ← hnm']
              exact match_as_means (viewOf s2) id inner.value nm _ v1 hid (hmv1.grow c2.2)
      · rename_i hbb1
        have hk1' := kindAt_of_not_at toks s1 inner.«end».val .KwAs g1.1 (fun h => hbb1 (hb1.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind (ev_run hsa1) (eventually_const (fun n => by
          simp [kont, resOf, SQ_tok, hk1']))⟩

theorem as_pattern_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hO : RuleSpec st toks src .or_pattern pattern.parse_or_pattern x)
    (hT : RuleSpec st toks src .pattern_capture_target pattern.parse_pattern_capture_target x) :
    RawSpec st toks src .as_pattern asPatternBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .as_pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (as_pattern_alt st toks src seeds pos x _ (by scalar_tac) hfit he hr hp hO hT))
  rw [chain_run st _ _ .as_pattern pos.val [] asPatAlt (as_pattern_not_leftRec st) (as_pattern_body st) n]
  rfl

theorem parse_as_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hO : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .or_pattern pattern.parse_or_pattern c)
    (hT : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .pattern_capture_target pattern.parse_pattern_capture_target c) :
    RuleSpec st toks src .as_pattern pattern.parse_as_pattern b := by
  rw [parse_as_pattern_eq]
  exact desc_rule_step st toks src .as_pattern asPatternBody b
    (fun c hc => as_pattern_raw_step st toks src hr c (hO c hc) (hT c hc))

end seedbed_python.parser
