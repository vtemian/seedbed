import Proofs.Parser.AtomProds
import Proofs.Parser.Assign
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def convBody : RuleFn := fun _ s pos _ => do
  let b ← parser.«at» s pos token.TokenKind.Exclamation
  if b
  then
    let i ← pos + 1#usize
    let b1 ← parser.«at» s i token.TokenKind.Name
    if b1
    then
      let (r1, state1) ← parser.action.add_name s tree.ExprContext.Load i
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i1 ← pos + 2#usize
        let r2 ← parser.matched val i1
        ok (r2, state1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
        ok (r2, state1)
    else
      let r1 ← no_match tree.NodeId
      ok (r1, s)
  else
    let r1 ← no_match tree.NodeId
    ok (r1, s)

theorem parse_fstring_conversion_eq : string.parse_fstring_conversion = fun src => viaDescend convBody src := by
  funext src s pos x
  unfold string.parse_fstring_conversion viaDescend convBody
  rfl

def convAlt : Spec.Peg Spec.Rule := .seq [.tok .Exclamation, .tok .Name]

theorem conv_body (st : Spec.Stubs) : (Spec.grammar st).body .fstring_conversion =
    .choice ([] ++ [convAlt]) := rfl

theorem conv_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .fstring_conversion = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem conv_action (st : Spec.Stubs) (toks : List Spec.Tok) (p q a b : Nat) :
    (Spec.grammar st).action src toks .fstring_conversion p q (.alt 0 (.seq [.tok a, .tok b])) =
      .node (.name .Load (Spec.tokSpan toks b)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.fstringConversionAction]

theorem kind_excl (k : token.TokenKind) :
    k.read_discriminant = token.TokenKind.Exclamation.read_discriminant ↔ k = .Exclamation := by
  cases k <;> simp [token.TokenKind.read_discriminant]

theorem conv_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos y : Usize) (f : Nat) (he : EndsEof toks) (hr : Room toks) (hp : pos.val < toks.val.length) :
    AltSpec st toks src seeds pos convBody y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n convAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .fstring_conversion pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold convBody
  step with at_kind_spec s pos .Exclamation kind_excl as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val _ ht hlt hk
    step as ⟨i, hi⟩
    step with at_kind_spec s i .Name kind_name as ⟨bb2, hbb2⟩
    split
    · rename_i hb2
      obtain ⟨hlt2, hk2⟩ := hbb2.mp hb2
      have hk2' := kindAt_of_at toks s i.val _ ht hlt2 hk2
      rw [hi] at hk2'
      step with add_name_exact toks s .Load i hg hr hlt2 as ⟨r1, s1, h1, h2, h3, h4⟩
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
          step as ⟨i1, hi1⟩
          step*
          subst r2_post
          have hlt3 : pos.val + 1 < toks.val.length := by
            have h0 := hlt2
            rw [ht, hi] at h0
            exact h0
          have hlt4 : pos.val + 2 ≤ toks.val.length := by
            have := next_lt_at he ht hlt2 hk2 (by simp)
            scalar_tac
          refine ⟨h1, h2, ⟨by scalar_tac, by scalar_tac, ?_⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
            ⟨by rw [h3]; exact MemoCorrect.grow hm h2.2, by rw [h3]; exact hms⟩,
            .seq [.tok pos.val, .tok (pos.val + 1)], ?_, ?_⟩
          · rw [viewOf_nodes hv]
            simp [hid]
          · have hpe : i1.val - 1 = pos.val + 1 := by scalar_tac
            have hkn : (toks.val[pos.val + 1]).kind = .Name := by
              subst ht
              have h0 := hk2
              simp only [hi] at h0
              exact h0
            simp only [hpe, hkn, Spec.isLayoutKind]
          · exact eventually_const (fun n => by simp [cx, convAlt, Spec.exec, Spec.execSeq, hk', hk2', hi1])
          · refine ⟨.name .Load (specSpan (toks.val[pos.val + 1]).range), ?_, ?_⟩
            · rw [conv_action]
              simp [tokSpan_spec toks (pos.val + 1) hlt3]
            · rw [hv]
              have hrng : (s.tokens.val[i.val]'hlt2).range = (toks.val[pos.val + 1]).range := by
                simp only [ht, hi]
              rw [hrng]
              exact name_means _ _ _ _ hid
    · rename_i hb2
      have hk2' := kindAt_of_not_at toks s i.val .Name ht (fun h => hb2 (hbb2.mpr h))
      rw [hi] at hk2'
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
        simp [cx, convAlt, Spec.exec, Spec.execSeq, Spec.Peg.isCut, hk', hk2'])⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Exclamation ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, convAlt, Spec.exec, Spec.execSeq, Spec.Peg.isCut, hk'])⟩

theorem conv_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) : RawSpec st toks src .fstring_conversion convBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .fstring_conversion _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _ (conv_alt st toks src seeds pos x _ he hr hp))
  rw [chain_run st _ _ .fstring_conversion pos.val [] convAlt (conv_not_leftRec st) (conv_body st) n]
  rfl

theorem parse_fstring_conversion_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks) :
    RuleSpec st toks src .fstring_conversion string.parse_fstring_conversion b := by
  rw [parse_fstring_conversion_eq]
  exact desc_rule_step st toks src .fstring_conversion convBody b
    (fun c hc => conv_raw_step st toks src hr c)

end seedbed_python.parser
