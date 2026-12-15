import Proofs.Parser.DefinitionClassDef
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def classDefBody : RuleFn := fun source state pos val => do
  let (r1, state1) ← compound.parse_decorators source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none => definition.parse_class_def_raw source state1 pos val
    | some decorators =>
      let r2 ← descend state1 decorators.«end» val
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s := alloc.vec.Vec.deref decorators.value
        definition.class_with_decorators source state1 decorators.«end» val2 s
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
        ok (r3, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_class_def_eq : definition.parse_class_def = viaDescend classDefBody := by
  funext src s pos x
  unfold definition.parse_class_def viaDescend classDefBody
  rfl

theorem class_def_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ (x.val + 1) / 2 - 1)
    (hfit : SeedsFit .class_def seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length)
    (hD : ListSpec st toks src .decorators compound.parse_decorators x)
    (hR : StmtSpec st toks src .class_def_raw definition.parse_class_def_raw x)
    (hL : ∀ c, c.val + 1 = x.val →
      ListSpec st toks src .type_params type_param.parse_type_params c)
    (hA : ∀ c, c.val + 1 = x.val →
      ArgsSpec st toks src .arguments expression.parse_arguments c)
    (hB : ∀ c, c.val + 1 = x.val → ListSpec st toks src .block compound.parse_block c) :
    AltSpecS st toks src seeds pos classDefBody x
      (fun n => cdChain st (specSrc src) (specToks toks) pos.val n) f
      (ActQ st (specSrc src) (specToks toks) .class_def pos.val) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold classDefBody
  step with hD seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
  step as ⟨cf1, hcf1⟩
  cases cf1 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf1
      subst hcf1
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      simp only [cdChain_eq]
      exact agree_first (i := 0) (lcl_err st toks src .decorators pos.val f (x.val / 2) (by scalar_tac)
        (viewOf s1) [.ref .class_def_raw] [] e g6) (by simp [resErr])
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      have hpass := pass_altS st toks src seeds .class_def .class_def_raw 1
        definition.parse_class_def_raw pos x f (class_def_actions st _ _ _)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hR
      refine WP.spec_mono (hpass s1 g1 (by rw [g2.1]; exact hml) g5 g7) ?_
      rintro ⟨r2, s2⟩ ⟨b1, b2, b3, b4, b5, b6⟩
      refine ⟨b1, g2.trans b2, b3, b4, b5, ?_⟩
      simp only [cdChain_eq]
      exact agree_next (cx_mono st _ _ pos.val cdAlt0)
        (ev_ref_fail st _ _ .decorators [.ref .class_def_raw] [] pos.val (ev_run g6))
        (agree_last (i := 1) (Q := ActQ st (specSrc src) (specToks toks) .class_def pos.val (viewOf s2)) b6)
    | some d =>
      simp only []
      obtain ⟨vs, hsd, hmv⟩ := g6
      obtain ⟨g31, g32, g33, g34⟩ := g3
      have hadv : pos.val < d.«end».val :=
        specAns_adv st _ _ .decorators pos.val d.«end».val _ (by decide) (by simp [specToks]; scalar_tac) hsd
      have hlt := notEof_lt he g4
      step with descend_full as ⟨r2, hr2⟩
      step as ⟨cf2, hcf2⟩
      rcases hr2 with ⟨v, hrv, hv⟩ | ⟨hx0, o, hro⟩
      · subst hrv
        cases cf2 with
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err e => simp [unbranch] at hcf2
        | Continue y =>
          have hyv : y = v := by simpa [unbranch] using hcf2.symm
          have hy : y.val + 1 = x.val := by rw [hyv]; exact hv
          simp only []
          refine WP.spec_mono (class_core st toks src seeds hr d.«end» y f (by scalar_tac)
            (SeedsFit.later hfit hadv) he hlt (hL y hy) (hA y hy) (hB y hy)
            (alloc.vec.Vec.deref d.value) vs s1 g1
            (by rw [g2.1]; exact hml) g5 g7 (by simpa [alloc.vec.Vec.deref] using hmv)) ?_
          rintro ⟨r3, s3⟩ ⟨b1, b2, b3, b4, b5, b6⟩
          refine ⟨b1, g2.trans b2, ?_, b4, b5, class_decorated_agree st toks src pos d.«end» f vs _ hsd r3 b6⟩
          cases r3 with
          | Ok o =>
            cases o with
            | none => trivial
            | some hit =>
              obtain ⟨c1, c2, c3⟩ := b3
              exact ⟨by scalar_tac, c2, c3⟩
          | Err e => trivial
      · subst hro
        have hf0 : f = 0 := by scalar_tac
        subst hf0
        cases cf2 with
        | Continue y => simp [unbranch] at hcf2
        | Break residual =>
          cases residual with
          | Ok y => exact nomatch y
          | Err e =>
            simp only [unbranch, core.result.Result.Err.injEq] at hcf2
            subst hcf2
            step*
            obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
            refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
            show cdChain st (specSrc src) (specToks toks) pos.val 0 = none
            rw [cdChain_eq]
            have : cx st (specSrc src) (specToks toks) pos.val 0 cdAlt0 = none := by
              exact ev_ref_none st _ _ .decorators [.ref .class_def_raw] [] pos.val 0 (by simp [Spec.run])
            rw [this]
            rfl

theorem class_def_raw_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hD : ListSpec st toks src .decorators compound.parse_decorators x)
    (hR : StmtSpec st toks src .class_def_raw definition.parse_class_def_raw x)
    (hL : ∀ c, c.val + 1 = x.val →
      ListSpec st toks src .type_params type_param.parse_type_params c)
    (hA : ∀ c, c.val + 1 = x.val →
      ArgsSpec st toks src .arguments expression.parse_arguments c)
    (hB : ∀ c, c.val + 1 = x.val → ListSpec st toks src .block compound.parse_block c) :
    RawSpecS st toks src .class_def classDefBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altS st toks src seeds .class_def _ x pos s _ (fun n => ?_) hg hml hm hms
    (class_def_alt st toks src seeds hr pos x _ (Nat.le_refl _) hfit he hp hD hR hL hA hB)
  rw [chain_run st _ _ .class_def pos.val [cdAlt0] (passAlt .class_def_raw) (class_def_not_leftRec st)
    (class_def_body st) n]
  rfl

theorem parse_class_def_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hD : ∀ c, c.val + 1 = b.val → ListSpec st toks src .decorators compound.parse_decorators c)
    (hR : ∀ c, c.val + 1 = b.val →
      StmtSpec st toks src .class_def_raw definition.parse_class_def_raw c)
    (hL : ∀ c, c.val + 2 = b.val →
      ListSpec st toks src .type_params type_param.parse_type_params c)
    (hA : ∀ c, c.val + 2 = b.val →
      ArgsSpec st toks src .arguments expression.parse_arguments c)
    (hB : ∀ c, c.val + 2 = b.val → ListSpec st toks src .block compound.parse_block c) :
    StmtSpec st toks src .class_def definition.parse_class_def b := by
  rw [parse_class_def_eq]
  exact desc_stmt_step st toks src .class_def classDefBody b
    (fun c hc => class_def_raw_raw_step st toks src hr c (hD c hc) (hR c hc)
      (fun c' h' => hL c' (by scalar_tac)) (fun c' h' => hA c' (by scalar_tac))
      (fun c' h' => hB c' (by scalar_tac)))

end seedbed_python.parser
