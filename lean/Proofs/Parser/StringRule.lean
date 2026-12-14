import Proofs.Parser.StringValues
import Proofs.Parser.AtomProds
import Proofs.Parser.Assign
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem is_letter_eq (b : U8) : string.is_letter b ⦃ r => r = Spec.isLetter b.val ⦄ := by
  unfold string.is_letter
  split_ifs <;> simp [Spec.isLetter] <;> scalar_tac

theorem prefix_end_loop_eq (source : Slice U8) (e : Usize) :
    ∀ (F : Nat) (index : Usize), e.val - index.val < F →
      string.prefix_end_loop source e index ⦃ r =>
        r.val = Spec.prefixEndLoop (specSrc source) F e.val index.val ⦄ := by
  intro F
  induction F with
  | zero => intro index h; scalar_tac
  | succ F ih =>
    intro index h
    unfold string.prefix_end_loop
    dsimp only
    split
    · rename_i h1
      split
      · rename_i h2
        step as ⟨i2, hi2⟩
        step with is_letter_eq i2 as ⟨b, hb⟩
        have hlt : index.val < source.val.length := by scalar_tac
        have hs : (specSrc source)[index.val]? = some i2.val := by simp [specSrc, hlt, hi2]
        have e1 : index.val < e.val := by scalar_tac
        by_cases hb' : b = true
        · have hlet : Spec.isLetter i2.val = true := hb ▸ hb'
          simp only [hb', ↓reduceIte]
          step as ⟨i3, hi3⟩
          refine WP.spec_mono (ih i3 (by scalar_tac)) ?_
          intro r hr
          rw [hr, hi3]
          simp [Spec.prefixEndLoop, hs, hlet, e1]
        · have hlet : Spec.isLetter i2.val = false := by
            rw [← hb]; simpa using hb'
          simp only [hb', Bool.false_eq_true, ↓reduceIte]
          simp [Spec.prefixEndLoop, hs, hlet]
      · rename_i h2
        have hlt : ¬ index.val < source.val.length := by scalar_tac
        have hs : (specSrc source)[index.val]? = none := by simp [specSrc]; scalar_tac
        simp [Spec.prefixEndLoop, hs]
    · rename_i h1
      have hn : ¬ index.val < e.val := by scalar_tac
      cases hq : (specSrc source)[index.val]? <;> simp [Spec.prefixEndLoop, hq, hn]

theorem prefix_has_loop_eq (source : Slice U8) (lower upper : U8) (e : Usize) :
    ∀ (F : Nat) (index : Usize), e.val - index.val < F → (index.val < e.val → e.val ≤ source.length) →
      string.prefix_has_loop source lower upper e index ⦃ r =>
        r = Spec.prefixHasLoop (specSrc source) lower.val upper.val F e.val index.val ⦄ := by
  intro F
  induction F with
  | zero => intro index h; scalar_tac
  | succ F ih =>
    intro index h hb
    unfold string.prefix_has_loop
    split
    · rename_i h1
      have e1 : index.val < e.val := by scalar_tac
      have hlt : index.val < source.val.length := by have := hb e1; scalar_tac
      step as ⟨i2, hi2⟩
      have hs : (specSrc source)[index.val]? = some i2.val := by simp [specSrc, hlt, hi2]
      split
      · rename_i h3
        have : i2.val = lower.val := by scalar_tac
        simp [Spec.prefixHasLoop, hs, e1, this]
      · rename_i h3
        split
        · rename_i h4
          have : i2.val = upper.val := by scalar_tac
          simp [Spec.prefixHasLoop, hs, e1, this]
        · rename_i h4
          have n3 : ¬ i2.val = lower.val := by scalar_tac
          have n4 : ¬ i2.val = upper.val := by scalar_tac
          step as ⟨i3, hi3⟩
          refine WP.spec_mono (ih i3 (by scalar_tac) (fun _ => hb e1)) ?_
          intro r hr
          rw [hr, hi3]
          simp [Spec.prefixHasLoop, hs, e1, n3, n4]
    · rename_i h1
      have hn : ¬ index.val < e.val := by scalar_tac
      simp [Spec.prefixHasLoop, hn]

theorem prefix_end_loop_le (source : Slice U8) (e index : Usize) :
    string.prefix_end_loop source e index ⦃ r => r.val ≤ max e.val index.val ⦄ := by
  unfold string.prefix_end_loop
  dsimp only
  split
  · split
    · step*
      all_goals scalar_tac
    · simp
  · simp
termination_by e.val - index.val
decreasing_by scalar_decr_tac

theorem prefix_has_eq (source : Slice U8) (range : text.TextRange) (lower upper : U8) :
    string.prefix_has source range lower upper ⦃ r =>
      r = Spec.prefixHas (specSrc source) (specSpan range) lower.val upper.val ⦄ := by
  unfold string.prefix_has string.prefix_end
  step with WP.spec_and (prefix_end_loop_eq source range.«end» (range.«end».val + 1) range.start
    (by scalar_tac)) (WP.spec_and (prefix_end_loop_spec source range.«end» range.start)
      (prefix_end_loop_le source range.«end» range.start)) as ⟨e, h1, h2, h3, h4⟩
  refine WP.spec_mono (prefix_has_loop_eq source lower upper e (range.«end».val + 1) range.start
    (by scalar_tac) (fun h => ?_)) ?_
  · exact h3 (by scalar_tac)
  · intro r hr
    rw [hr]
    simp only [Spec.prefixHas, Spec.prefixEnd, specSpan, h1]

theorem string_kind_eq (source : Slice U8) (range : text.TextRange) :
    string.string_kind source range ⦃ k =>
      constantOf k = some (Spec.stringKind (specSrc source) (specSpan range)) ⦄ := by
  unfold string.string_kind
  step with prefix_has_eq source range 98#u8 66#u8 as ⟨b, hb⟩
  unfold Spec.stringKind
  split
  · rename_i h
    have h' : Spec.prefixHas (specSrc source) (specSpan range) 98 66 = true := hb ▸ h
    simp [h', constantOf]
  · rename_i h
    have h' : Spec.prefixHas (specSrc source) (specSpan range) 98 66 = false := by
      rw [← hb]; simpa using h
    simp [h', constantOf]

theorem literal_means (l : View) (id : tree.NodeId) (uni : Option tree.Literal) (v : tree.Literal)
    (c : Spec.Constant) (hc : constantOf v.kind = some c) (hid : id.val = l.nodes.length) :
    Means (l.push ⟨.Expr (.Constant v uni), v.range⟩) id (.constant c (specSpan v.range)) :=
  ⟨1, by simp [meaning, View.push, hid, hc]⟩

def stringBody : RuleFn := fun source s pos _ => do
  let b ← parser.«at» s pos token.TokenKind.String
  if b
  then
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice token.Token) s.tokens pos
    let kind ← string.string_kind source t.range
    let o ← string.unicode_marker source t.range
    let (r1, state1) ← parser.action.add_literal s { range := t.range, kind } o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← pos + 1#usize
      let r2 ← parser.matched val i
      ok (r2, state1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else
    let r1 ← no_match tree.NodeId
    ok (r1, s)

theorem parse_string_eq : string.parse_string = viaDescend stringBody := by
  funext src s pos x
  unfold string.parse_string viaDescend stringBody
  rfl

def stringAlt : Spec.Peg Spec.Rule := .seq [.tok .String]

theorem string_body (st : Spec.Stubs) : (Spec.grammar st).body .string = .choice ([] ++ [stringAlt]) := rfl

theorem string_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .string = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem string_action (st : Spec.Stubs) (toks : List Spec.Tok) (p q a : Nat) :
    (Spec.grammar st).action src toks .string p q (.alt 0 (.seq [.tok a])) =
      .node (.constant (Spec.stringKind src (Spec.tokSpan toks a)) (Spec.tokSpan toks a)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.stringAction]

theorem kind_string (k : token.TokenKind) :
    k.read_discriminant = token.TokenKind.String.read_discriminant ↔ k = .String := by
  cases k <;> simp [token.TokenKind.read_discriminant]

theorem string_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length) :
    AltSpec st toks src seeds pos stringBody y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n stringAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .string pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold stringBody
  step with at_kind_spec s pos .String kind_string as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val _ ht hlt hk
    step as ⟨t, htt⟩
    step with string_kind_eq src t.range as ⟨kind, hkind⟩
    step as ⟨o⟩
    step with add_literal_exact toks s ⟨t.range, kind⟩ o hg hr as ⟨r1, s1, h1, h2, h3, h4⟩
    rcases h4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hv⟩
    · step as ⟨cf, hcf⟩
      cases cf with
      | Continue v => simp [unbranch] at hcf
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [unbranch, core.result.Result.Err.injEq] at hcf
          subst hcf
          step*
          subst_vars
          exact ⟨h1, h2, trivial, trivial, trivial, hbig⟩
    · step as ⟨cf, hcf⟩
      cases cf with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e => simp [unbranch] at hcf
      | Continue val =>
        simp only [unbranch, core.result.Result.Ok.injEq] at hcf
        subst hcf
        step*
        subst r2_post
        have hlt' : pos.val < toks.val.length := hp
        have hne := next_lt_at he ht hlt hk (by simp)
        have htr : t = toks.val[pos.val] := by
          subst ht
          simp [htt]
        refine ⟨h1, h2, ⟨by scalar_tac, by scalar_tac, ?_⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
          ⟨by rw [h3]; exact MemoCorrect.grow hm h2.2, by rw [h3]; exact hms⟩,
          .seq [.tok pos.val], ?_, ?_⟩
        · rw [viewOf_nodes hv]
          simp [hid]
        · have hpe : i.val - 1 = pos.val := by scalar_tac
          have hkt : (toks.val[pos.val]).kind = .String := by subst ht; exact hk
          simp only [hpe, hkt, Spec.isLayoutKind]
        · exact eventually_const (fun n => by
            simp [cx, stringAlt, Spec.exec, Spec.execSeq, hk', ‹i.val = _›])
        · refine ⟨.constant (Spec.stringKind (specSrc src) (specSpan t.range)) (specSpan t.range), ?_, ?_⟩
          · rw [string_action, htr, tokSpan_spec toks pos.val hlt']
          · rw [hv]
            exact literal_means _ _ _ _ _ hkind hid
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .String ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, stringAlt, Spec.exec, Spec.execSeq, hk'])⟩

theorem string_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) : RawSpec st toks src .string stringBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .string _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _ (string_alt st toks src seeds pos x _ he hr hp))
  rw [chain_run st _ _ .string pos.val [] stringAlt (string_not_leftRec st) (string_body st) n]
  rfl

theorem parse_string_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks) : RuleSpec st toks src .string string.parse_string b := by
  rw [parse_string_eq]
  exact desc_rule_step st toks src .string stringBody b (fun c hc => string_raw_step st toks src hr c)

end seedbed_python.parser
