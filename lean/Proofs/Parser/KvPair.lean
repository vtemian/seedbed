import Proofs.Parser.KvInst
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem run_mono_fn (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (q : Nat) (N : Spec.Rule) :
    Mono (fun n => Spec.run (Spec.grammar st) src toks n [] q N) :=
  fun n m h => Spec.run_le _ _ (Spec.grammar st) n m h _ q N

theorem ke_err {T : Type} (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {Q : Spec.PTree Spec.Value → Hit T → Prop}
    (e : error.ParseError)
    (a : Agrees st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    AgreeG (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] q N).bind
      (kont st (specSrc src) (specToks toks) n rest acc)) f Q nodes.Big (.Err e) := by
  cases e with
  | InvalidSyntax o =>
    exact eventually_bind (ev_run a) (eventually_const (fun n => by simp [kont, resOf]))
  | TooDeep o =>
    show (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] q N).bind _ = none
    rw [run_none_of_parseRule (parseRule_none_le st _ _ hf a)]
    rfl
  | TooLarge => exact a

abbrev KvT := Option tree.NodeId × tree.NodeId

def kvBody : PairFnT KvT := fun source state pos val => do
  let (r1, state1) ← expression.parse_expression source state pos val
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
        let (r2, state2) ← expression.parse_expression source state1 i val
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

theorem parse_kvpair_eq : display.parse_kvpair = viaDescendG kvBody := by
  funext src s pos x
  unfold display.parse_kvpair viaDescendG kvBody
  rfl

def kvAlt : Spec.Peg Spec.Rule := .seq [.ref .expression, .tok .Colon, .ref .expression]

theorem kv_body (st : Spec.Stubs) : (Spec.grammar st).body .kvpair = .choice ([] ++ [kvAlt]) := rfl

theorem kv_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .kvpair = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem kvActionHolds (st : Spec.Stubs) (toks : List Spec.Tok) (p q c : Nat) (a b : Spec.Node) :
    (Spec.grammar st).action src toks .kvpair p q (.alt 0 (.seq [.val (.node a), .tok c, .val (.node b)])) =
      .pair (some a) b := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.kvpairAction]

theorem kv_second (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n q : Nat)
    (t : Spec.PTree Spec.Value) (hk : Spec.kindAt toks q = some .Colon) :
    SQ st src toks n [.tok .Colon, .ref .expression] ([] ++ [t]) q =
      (Spec.run (Spec.grammar st) src toks n [] (q + 1) .expression).bind
        (kont st src toks n [] ([] ++ [t] ++ [.tok q])) := by
  rw [SQ_tok]
  simp only [hk, ↓reduceIte]
  rw [SQ_ref]

theorem kv_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .kvpair seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hE : RuleSpec st toks src .expression expression.parse_expression x) :
    AltSpecG st toks src seeds pos kvBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n kvAlt) f
      (fun nodes t hit => ActQG st (specSrc src) (specToks toks) .kvpair pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n kvAlt) = fun n =>
      (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .expression).bind
        (kont st (specSrc src) (specToks toks) n [.tok .Colon, .ref .expression] []) := by
    funext n
    show SQ st _ _ n _ [] pos.val = _
    rw [SQ_ref]
  rw [hF]
  unfold kvBody
  step with hE seeds s pos he (SeedsFit.lower hfit (by simp [rank])) hg hp hml hm hms as ⟨r1, s1, h1⟩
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
      exact ⟨g1, g2, trivial, trivial, trivial, ke_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit KvT))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none st toks src _ _ _ _ g6⟩
    | some key =>
      simp only []
      obtain ⟨v1, hsa1, hmv1⟩ := g6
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
        have hsec : ∀ n, kont st (specSrc src) (specToks toks) n [.tok .Colon, .ref .expression] []
            (resOf (.matched (.node v1) key.«end».val)) =
            (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (key.«end».val + 1) .expression).bind
              (kont st (specSrc src) (specToks toks) n [] ([] ++ [.val (.node v1)] ++ [.tok key.«end».val])) :=
          fun n => kv_second st _ _ n _ _ hk1'
        step with hE seeds s1 i he (SeedsFit.later hfit (by rw [hi']; scalar_tac)) g1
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
            refine agreeG_bind (run_mono_fn st _ _ _ _) (ev_run hsa1) ?_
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
            exact eventually_bind (ev_run hsa1) (by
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
            have hev : Eventually (fun n => (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val
                .expression).bind (kont st (specSrc src) (specToks toks) n [.tok .Colon, .ref .expression] []))
                (.ok (.seq [.val (.node v1), .tok key.«end».val, .val (.node v2)]) value.«end».val) :=
              eventually_bind (ev_run hsa1) (by
                simp only [funext hsec]
                exact eventually_bind (ev_run hsa2) (eventually_const (fun n => by simp [kont, resOf, SQ_nil])))
            refine ⟨c1, g2.trans c2, ⟨by scalar_tac, d2, ?_, d3⟩, c4, ⟨c5, c7⟩,
              .seq [.val (.node v1), .tok key.«end».val, .val (.node v2)], hev,
              .pair (some v1) v2, kvActionHolds st _ _ _ _ _ _, some v1, v2, rfl, ?_, hmv2⟩
            · intro k hk
              have hk' : key.value = k := by simpa using hk
              subst hk'
              exact Nat.lt_of_lt_of_le h33 hlen
            · exact hmv1.grow c2.2
      · rename_i hbb1
        have hk1' := kindAt_of_not_at toks s1 key.«end».val .Colon g1.1 (fun h => hbb1 (hb1.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit KvT))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, eventually_bind (ev_run hsa1) (eventually_const (fun n => by
          simp [kont, resOf, SQ_tok, hk1']))⟩

theorem kv_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (x : Usize) (hE : RuleSpec st toks src .expression expression.parse_expression x) :
    RawSpecG st toks src .kvpair kvBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altG st toks src seeds .kvpair _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specG st toks src seeds pos x _ _ _ 0 _
      (kv_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hE))
  rw [chain_run st _ _ .kvpair pos.val [] kvAlt (kv_not_leftRec st) (kv_body st) n]
  rfl

theorem parse_kvpair_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize)
    (hE : ∀ c, c.val + 1 = b.val → RuleSpec st toks src .expression expression.parse_expression c) :
    SpecG st toks src .kvpair display.parse_kvpair b := by
  rw [parse_kvpair_eq]
  exact desc_g_step st toks src .kvpair kvBody b (fun c hc => kv_raw_step st toks src c (hE c hc))

end seedbed_python.parser
