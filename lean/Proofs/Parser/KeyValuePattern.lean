import Proofs.Parser.KeyValuePatternBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def keyChoice : Spec.Peg Spec.Rule := .choice [.ref .literal_expr, .ref .attr]

def keyFn : RuleFn := refChain (.literal_expr, pattern.parse_literal_expr) [(.attr, pattern.parse_attr)]

def kvpBody : PairFnT KvT := fun source state pos val => do
  let (r1, state1) ← keyFn source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none =>
      let r2 ← no_match KvT
      ok (r2, state1)
    | some key =>
      let b ← parser.«at» state1 key.«end» token.TokenKind.Colon
      if b
      then
        let i ← key.«end» + 1#usize
        let (r2, state2) ← pattern.parse_pattern source state1 i val
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          match val2 with
          | none =>
            let r3 ← no_match KvT
            ok (r3, state2)
          | some value =>
            let r3 ← matched (some key.value, value.value) value.«end»
            ok (r3, state2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option (Hit KvT)) (core.convert.FromSame error.ParseError) residual
          ok (r3, state2)
      else
        let r2 ← no_match KvT
        ok (r2, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit KvT)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_key_value_pattern_eq :
    pattern.parse_key_value_pattern = viaDescendG kvpBody := by
  funext src s pos x
  unfold pattern.parse_key_value_pattern viaDescendG kvpBody keyFn refChain orElse
    pattern.key_literal_or_attr
  rfl

def kvpAlt : Spec.Peg Spec.Rule := .seq [keyChoice, .tok .Colon, .ref .pattern]

theorem kvp_body (st : Spec.Stubs) :
    (Spec.grammar st).body .key_value_pattern = .choice ([] ++ [kvpAlt]) := rfl

theorem kvp_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .key_value_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem kvpActionHolds (st : Spec.Stubs) (toks : List Spec.Tok) (p q c j : Nat) (a b : Spec.Node) :
    (Spec.grammar st).action src toks .key_value_pattern p q
      (.alt 0 (.seq [.alt j (.val (.node a)), .tok c, .val (.node b)])) = .pair (some a) b := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.keyValuePatternAction]

theorem kvp_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .key_value_pattern seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hL : RuleSpec st toks src .literal_expr pattern.parse_literal_expr x)
    (hA : RuleSpec st toks src .attr pattern.parse_attr x)
    (hP : RuleSpec st toks src .pattern pattern.parse_pattern x) :
    AltSpecG st toks src seeds pos kvpBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n kvpAlt) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) .key_value_pattern pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n kvpAlt) = fun n =>
      (cx st (specSrc src) (specToks toks) pos.val n keyChoice).bind
        (kont st (specSrc src) (specToks toks) n [.tok .Colon, .ref .pattern] []) := by
    funext n
    show SQ st _ _ n _ [] pos.val = _
    rw [SQ_gen st _ _ n _ rfl]
    rfl
  have hinner : AltSpec st toks src seeds pos keyFn x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n keyChoice) f
      (fun nodes t hit => ∃ j v, t = .alt j (.val (.node v)) ∧ Means nodes hit.value v) :=
    refChain_spec st toks src seeds pos x f hf he hp
      [(.attr, pattern.parse_attr)] (.literal_expr, pattern.parse_literal_expr) 0
      (fun y hy => by
        simp at hy
        rcases hy with rfl | rfl <;> exact SeedsFit.lower hfit (by decide))
      (fun y hy => by
        simp at hy
        rcases hy with rfl | rfl
        exacts [hL, hA])
  rw [hF]
  unfold kvpBody
  step with hinner s hg hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h1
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
      exact ⟨g1, g2, trivial, trivial, trivial, agreeG_exit_err (K := fun n => kont st (specSrc src) (specToks toks) n [.tok .Colon, .ref .pattern] [])
        (fun n => rfl) err g6⟩
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit KvT))›
      exact ⟨g1, g2, trivial, trivial, g5, agreeG_exit_none (fun n => rfl) g6⟩
    | some key =>
      simp only []
      obtain ⟨t, hev, j, v1, rfl, hmv1⟩ := g6
      obtain ⟨h31, h32, h33⟩ := g3
      step with at_kind_spec s1 key.«end» .Colon
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
      split
      · rename_i hbb1
        obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
        have hk1' := kindAt_of_at toks s1 key.«end».val .Colon g1.1 hlt1 hk1
        have hnext := next_lt_at he g1.1 hlt1 hk1 (by simp)
        step as ⟨i, hi⟩
        have hi' : i.val = key.«end».val + 1 := hi
        have hsec : ∀ n, kont st (specSrc src) (specToks toks) n [.tok .Colon, .ref .pattern] []
            (.ok (.alt j (.val (.node v1))) key.«end».val) =
            (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (key.«end».val + 1) .pattern).bind
              (kont st (specSrc src) (specToks toks) n [] ([] ++ [.alt j (.val (.node v1))] ++ [.tok key.«end».val])) :=
          fun n => pair_second st _ _ n _ _ _ hk1'
        step with hP seeds s1 i he (SeedsFit.later hfit (by rw [hi']; scalar_tac)) g1
          (by rw [hi']; exact hnext) (by rw [g2.1]; exact hml) g5.1 g5.2 as ⟨r2, s2, h2⟩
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
            refine agreeG_bind (cx_mono st _ _ _ _) hev ?_
            simp only [funext hsec]
            exact ke_err st toks src _ _ _ _ hf _ _ _ _ c6
        | Continue val2 =>
          simp only [unbranch] at hcf2
          subst hcf2
          cases val2 with
          | none =>
            simp only []
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit KvT))›
            refine ⟨c1, g2.trans c2, trivial, trivial, ⟨c5, c7⟩, ?_⟩
            exact eventually_bind hev (by
              simp only [funext hsec]
              exact lc_none st toks src _ _ _ _ c6)
          | some value =>
            simp only []
            obtain ⟨v2, hsa2, hmv2⟩ := c6
            obtain ⟨d1, d2, d3⟩ := c3
            step as ⟨r3, hr3⟩
            subst hr3
            have hlen : s1.arena.nodes.val.length ≤ s2.arena.nodes.val.length := by
              have := c2.2.1.length_le
              simpa [viewOf, treeView] using this
            have hev2 : Eventually (fun n => (cx st (specSrc src) (specToks toks) pos.val n keyChoice).bind
                (kont st (specSrc src) (specToks toks) n [.tok .Colon, .ref .pattern] []))
                (.ok (.seq [.alt j (.val (.node v1)), .tok key.«end».val, .val (.node v2)]) value.«end».val) :=
              eventually_bind hev (by
                simp only [funext hsec]
                exact eventually_bind (ev_run hsa2) (eventually_const (fun n => by simp [kont, resOf, SQ_nil])))
            refine ⟨c1, g2.trans c2, ⟨by scalar_tac, d2, ?_, d3⟩, c4, ⟨c5, c7⟩,
              .seq [.alt j (.val (.node v1)), .tok key.«end».val, .val (.node v2)], hev2,
              .pair (some v1) v2, kvpActionHolds st _ _ _ _ _ _ _, some v1, v2, rfl, ?_, hmv2⟩
            · intro k hk
              have hk' : key.value = k := by simpa using hk
              subst hk'
              exact Nat.lt_of_lt_of_le h33 hlen
            · exact hmv1.grow c2.2
      · rename_i hbb1
        have hk1' := kindAt_of_not_at toks s1 key.«end».val .Colon g1.1 (fun h => hbb1 (hb1.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit KvT))›
        exact ⟨g1, g2, trivial, trivial, g5, eventually_bind hev (eventually_const (fun n => by
          simp [kont, SQ_tok, hk1']))⟩

theorem kvp_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hL : RuleSpec st toks src .literal_expr pattern.parse_literal_expr x)
    (hA : RuleSpec st toks src .attr pattern.parse_attr x)
    (hP : RuleSpec st toks src .pattern pattern.parse_pattern x) :
    RawSpecG st toks src .key_value_pattern kvpBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altG st toks src seeds .key_value_pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specG st toks src seeds pos x _ _ _ 0 _
      (kvp_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hL hA hP))
  rw [chain_run st _ _ .key_value_pattern pos.val [] kvpAlt (kvp_not_leftRec st) (kvp_body st) n]
  rfl

theorem parse_key_value_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize)
    (hL : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .literal_expr pattern.parse_literal_expr c)
    (hA : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .attr pattern.parse_attr c)
    (hP : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .pattern pattern.parse_pattern c) :
    SpecG st toks src .key_value_pattern pattern.parse_key_value_pattern b := by
  rw [parse_key_value_pattern_eq]
  exact desc_g_step st toks src .key_value_pattern kvpBody b
    (fun c hc => kvp_raw_step st toks src c (hL c hc) (hA c hc) (hP c hc))

end seedbed_python.parser
