import Proofs.Parser.ImportTargets
import Proofs.Parser.TypeParamSeq
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def typeParamsAlt : Spec.Peg Spec.Rule := .seq [.tok .Lsqb, .ref .type_param_seq, .tok .Rsqb]

def typeParamsBody : ListFn := fun source state pos val => do
  let b ← parser.«at» state pos token.TokenKind.Lsqb
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← type_param.parse_type_param_seq source state i val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none => do
        let r2 ← parser.no_match (alloc.vec.Vec tree.NodeId)
        ok (r2, state1)
      | some params => do
        let b1 ← parser.«at» state1 params.«end» token.TokenKind.Rsqb
        if b1
        then
          let i1 ← params.«end» + 1#usize
          let r2 ← parser.matched params.value i1
          ok (r2, state1)
        else
          let r2 ← parser.no_match (alloc.vec.Vec tree.NodeId)
          ok (r2, state1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit (alloc.vec.Vec tree.NodeId))) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else
    let r1 ← parser.no_match (alloc.vec.Vec tree.NodeId)
    ok (r1, state)

theorem parse_type_params_eq : type_param.parse_type_params = viaDescendL typeParamsBody := by
  funext src s pos x
  unfold type_param.parse_type_params viaDescendL typeParamsBody
  rfl

theorem type_params_body (st : Spec.Stubs) : (Spec.grammar st).body .type_params =
    .choice ([] ++ [typeParamsAlt]) := rfl

theorem type_params_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .type_params = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem type_params_act (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q a b : Nat)
    (ns : List Spec.Node) :
    (Spec.grammar st).action src toks .type_params p q
      (.alt 0 (.seq [.tok a, .val (.nodes ns), .tok b])) = .nodes ns := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.typeParamsAction]

theorem type_params_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .type_params seeds pos.val) (he : EndsEof toks)
    (hL : ListSpec st toks src .type_param_seq type_param.parse_type_param_seq x) :
    AltSpecV st toks src seeds pos typeParamsBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n typeParamsAlt) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .type_params pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold typeParamsBody
  step with at_kind_spec s pos .Lsqb (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Lsqb ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n typeParamsAlt) = fun n =>
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1)
          .type_param_seq).bind
          (kont st (specSrc src) (specToks toks) n [.tok .Rsqb] [.tok pos.val]) := by
      funext n
      show SQ st _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte]
      rw [SQ_ref]
      rfl
    rw [hF]
    step with hL seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext) hml hm hms
      as ⟨r1, s1, h1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
    have hi' : i.val = pos.val + 1 := hi
    rw [hi'] at g6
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
        exact ⟨g1, g2, trivial, trivial, trivial, lcv_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lcv_none st toks src _ _ _ _ g6⟩
      | some params =>
        simp only []
        obtain ⟨vs, hsa, hmv⟩ := g6
        obtain ⟨h31, h32, h33, h34⟩ := g3
        step with at_kind_spec s1 params.«end» .Rsqb
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
        split
        · rename_i hbb1
          obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
          have hk1' := kindAt_of_at toks s1 params.«end».val .Rsqb g1.1 hlt1 hk1
          have hlt1' : params.«end».val < toks.val.length := by rw [← g1.1]; exact hlt1
          have hkt : (toks.val[params.«end».val]'hlt1').kind = .Rsqb := by
            have := g1.1
            subst this
            exact hk1
          step as ⟨i1, hi1⟩
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (some _)›
          refine ⟨g1, g2, ⟨by scalar_tac, by scalar_tac, ?_, h34⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
            ⟨g5, g7⟩, .seq [.tok pos.val, .val (.nodes vs), .tok params.«end».val],
            lcv_yes st toks src _ _ _ vs _ _ _ hsa (fun n => by
              rw [SQ_tok]
              simp [hk1', hi1, SQ_nil]),
            vs, type_params_act st _ _ _ _ _ _ _, hmv⟩
          · rcases h33 with h | h
            · exact Or.inl (by scalar_tac)
            · exact Or.inr h
          · have e : i1.val - 1 = params.«end».val := by scalar_tac
            simp only [e, hkt]
            decide
        · rename_i hbb1
          have hk1n : Spec.kindAt (specToks toks) params.«end».val ≠ some .Rsqb :=
            kindAt_of_not_at toks s1 params.«end».val .Rsqb g1.1 (fun h => hbb1 (hb1.mpr h))
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lcv_yes st toks src _ _ _ vs _ _ _ hsa
            (fun n => by rw [SQ_tok]; simp [hk1n])⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .Lsqb ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, typeParamsAlt, Spec.exec, Spec.execSeq, hk'])⟩

theorem type_params_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (x : Usize)
    (hL : ListSpec st toks src .type_param_seq type_param.parse_type_param_seq x) :
    RawSpecL st toks src .type_params typeParamsBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altV st toks src seeds .type_params _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specV st toks src seeds pos x _ _ _ 0 _
      (type_params_alt st toks src seeds pos x _ (by scalar_tac) hfit he hL))
  rw [chain_run st _ _ .type_params pos.val [] typeParamsAlt
    (type_params_not_leftRec st) (type_params_body st) n]
  rfl

theorem parse_type_params_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (_hr : Room toks)
    (hL : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .type_param_seq type_param.parse_type_param_seq c) :
    ListSpec st toks src .type_params type_param.parse_type_params b := by
  rw [parse_type_params_eq]
  exact desc_list_step st toks src .type_params typeParamsBody b
    (fun c hc => type_params_raw_step st toks src c (hL c hc))

end seedbed_python.parser
