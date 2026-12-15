import Proofs.Parser.DefinitionFunctionRaw
import Proofs.Parser.DefinitionClassDefStep
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def fdAlt0 : Spec.Peg Spec.Rule := .seq [.ref .decorators, .ref .function_def_raw]

theorem fn_def_body : Spec.pythonGrammar.body .function_def =
    .choice ([fdAlt0] ++ [passAlt .function_def_raw]) := rfl

theorem fn_def_not_leftRec : Spec.pythonGrammar.leftRec .function_def = false := by
  simp [grammar_leftRec, Spec.Rule.leftRecursive]

theorem fn_def_actions (src : List Nat) (toks : List Spec.Tok) (p : Nat) :
    ∀ q v, Spec.pythonGrammar.action src toks .function_def p q (.alt 1 (.seq [.val (.node v)])) = .node v := by
  intro q v
  simp [grammar_action, Spec.spineAction,
    Spec.decoratedDefinitionAction, Spec.passOn]

def fdChain (src : List Nat) (toks : List Spec.Tok) (pos n : Nat) :
    Option (Spec.Res Spec.Value) :=
  chainTo ([fdAlt0].map (cx src toks pos n)) 0 (cx src toks pos n (passAlt .function_def_raw))

theorem fdChain_eq (src : List Nat) (toks : List Spec.Tok) (pos n : Nat) :
    fdChain src toks pos n = (cx src toks pos n fdAlt0).bind
      (chooseNext 0 ((cx src toks pos n (passAlt .function_def_raw)).bind (chooseNext 1 (some .fail)))) :=
  rfl

theorem fn_decorated_agree (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (pos pos' : Usize) (f : Nat) (vs : List Spec.Node) (nodes : View)
    (hsd : SpecAns (specSrc src) (specToks toks) .decorators pos.val (.matched (.nodes vs) pos'.val))
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError)
    (a6 : Agree (fun n => cx (specSrc src) (specToks toks) pos'.val n
        (fnAltOf (specToks toks) pos'.val)) f
      (FunQ (specSrc src) (specToks toks) pos'.val (fnIdx (specToks toks) pos'.val) vs nodes)
      nodes.Big r) :
    Agree (fun n => fdChain (specSrc src) (specToks toks) pos.val n) f
      (ActQ (specSrc src) (specToks toks) .function_def pos.val nodes) nodes.Big r := by
  have hAt := decorators_at src toks pos.val _ _ hsd
  have hAt0 : Spec.kindAt (specToks toks) pos.val ≠ some .KwDef := by rw [hAt]; simp
  have hAt1 : Spec.kindAt (specToks toks) pos.val ≠ some .KwAsync := by rw [hAt]; simp
  have hf1 := fn_raw_fail_at (specSrc src) (specToks toks) pos.val hAt0 hAt1
  have hevd := ev_run hsd
  have hpass : Eventually (fun n => (cx (specSrc src) (specToks toks) pos.val n
      (passAlt .function_def_raw)).bind (chooseNext 1 (some .fail))) .fail :=
    eventually_bind (F := fun n => cx (specSrc src) (specToks toks) pos.val n (passAlt .function_def_raw))
      (G := fun n a => chooseNext 1 (some .fail) a)
      (ev_ref_fail _ _ .function_def_raw [] [] pos.val hf1) (eventually_const (fun _ => rfl))
  simp only [fdChain_eq]
  cases r with
  | Ok o =>
    cases o with
    | none =>
      refine agree_next (cx_mono _ _ pos.val fdAlt0) ?_ hpass
      exact ev_ref_ok _ _ .decorators _ _ pos.val pos'.val _ hevd
        (ev_ref_fail _ _ .function_def_raw [] _ pos'.val (fn_run_fail _ _ pos'.val a6))
    | some hit =>
      obtain ⟨t, hev, n, hn, hmn⟩ := a6
      refine agree_first (i := 0) ?_ (by simp)
      refine ⟨.seq [.val (.nodes vs), .val (.node n)], ?_, decF vs n, ?_, hmn⟩
      · exact ev_ref_ok _ _ .decorators _ _ pos.val pos'.val _ hevd
          (ev_ref_ok _ _ .function_def_raw [] _ pos'.val hit.«end».val _
            (fn_run_ok _ _ pos'.val hit.«end».val t n hev hn)
            (eventually_const (fun m => by simp [SQ_nil])))
      · simp [grammar_action, Spec.spineAction,
          Spec.decoratedDefinitionAction, (fn_action_node _ _ _ _ _ _ _ hn).2 vs]
  | Err e =>
    cases e with
    | InvalidSyntax o =>
      refine agree_first (i := 0) ?_ (by simp)
      exact ev_ref_ok _ _ .decorators _ _ pos.val pos'.val _ hevd
        (ev_ref_error _ _ .function_def_raw [] _ pos'.val (fn_run_err _ _ pos'.val a6))
    | TooDeep o =>
      refine agree_first (i := 0) ?_ (by simp)
      exact sq_ref_ok_none _ _ .decorators [.ref .function_def_raw] [] pos.val pos'.val _ f hevd
        (ev_ref_none _ _ .function_def_raw [] _ pos'.val f (fn_run_none _ _ pos'.val f a6))
    | TooLarge =>
      exact agree_first (i := 0) a6 (by simp)


def fnDefBody : RuleFn := fun source state pos val => do
  let (r1, state1) ← compound.parse_decorators source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none => definition.parse_function_def_raw source state1 pos val
    | some decorators =>
      let r2 ← descend state1 decorators.«end» val
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s := alloc.vec.Vec.deref decorators.value
        definition.function_with_decorators source state1 decorators.«end» val2 s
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

theorem parse_function_def_eq : definition.parse_function_def = viaDescend fnDefBody := by
  funext src s pos x
  unfold definition.parse_function_def viaDescend fnDefBody
  rfl

theorem fn_def_alt (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ (x.val + 1) / 2 - 1)
    (hfit : SeedsFit .function_def seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length)
    (hD : ListSpec toks src .decorators compound.parse_decorators x)
    (hR : StmtSpec toks src .function_def_raw definition.parse_function_def_raw x)
    (hL : ∀ c, c.val + 1 = x.val →
      ListSpec toks src .type_params type_param.parse_type_params c)
    (hP : ∀ c, c.val + 1 = x.val → RuleSpec toks src .params parameter.parse_params c)
    (hE : ∀ c, c.val + 1 = x.val → RuleSpec toks src .expression expression.parse_expression c)
    (hF : ∀ c, c.val + 1 = x.val →
      RuleSpec toks src .func_type_comment definition.parse_func_type_comment c)
    (hB : ∀ c, c.val + 1 = x.val → ListSpec toks src .block compound.parse_block c) :
    AltSpecS toks src seeds pos fnDefBody x
      (fun n => fdChain (specSrc src) (specToks toks) pos.val n) f
      (ActQ (specSrc src) (specToks toks) .function_def pos.val) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold fnDefBody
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
      simp only [fdChain_eq]
      exact agree_first (i := 0) (lcl_err toks src .decorators pos.val f (x.val / 2) (by scalar_tac)
        (viewOf s1) [.ref .function_def_raw] [] e g6) (by simp [resErr])
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      have hpass := pass_altS toks src seeds .function_def .function_def_raw 1
        definition.parse_function_def_raw pos x f (fn_def_actions _ _ _)
        (SeedsFit.lower hfit (by decide)) he hp (by scalar_tac) hR
      refine WP.spec_mono (hpass s1 g1 (by rw [g2.1]; exact hml) g5 g7) ?_
      rintro ⟨r2, s2⟩ ⟨b1, b2, b3, b4, b5, b6⟩
      refine ⟨b1, g2.trans b2, b3, b4, b5, ?_⟩
      simp only [fdChain_eq]
      exact agree_next (cx_mono _ _ pos.val fdAlt0)
        (ev_ref_fail _ _ .decorators [.ref .function_def_raw] [] pos.val (ev_run g6))
        (agree_last (i := 1) (Q := ActQ (specSrc src) (specToks toks) .function_def pos.val (viewOf s2)) b6)
    | some d =>
      simp only []
      obtain ⟨vs, hsd, hmv⟩ := g6
      obtain ⟨g31, g32, g33, g34⟩ := g3
      have hadv : pos.val < d.«end».val :=
        specAns_adv _ _ .decorators pos.val d.«end».val _ (by decide) (by simp [specToks]; scalar_tac) hsd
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
          refine WP.spec_mono (fn_core toks src seeds hr d.«end» y f (by scalar_tac)
            (SeedsFit.later hfit hadv) he (hL y hy) (hP y hy) (hE y hy) (hF y hy) (hB y hy)
            (alloc.vec.Vec.deref d.value) vs s1 g1
            (by rw [g2.1]; exact hml) g5 g7 (by simpa [alloc.vec.Vec.deref] using hmv)) ?_
          rintro ⟨r3, s3⟩ ⟨b1, b2, b3, b4, b5, b6⟩
          refine ⟨b1, g2.trans b2, ?_, b4, b5, fn_decorated_agree toks src pos d.«end» f vs _ hsd r3 b6⟩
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
            show fdChain (specSrc src) (specToks toks) pos.val 0 = none
            rw [fdChain_eq]
            have : cx (specSrc src) (specToks toks) pos.val 0 fdAlt0 = none := by
              exact ev_ref_none _ _ .decorators [.ref .function_def_raw] [] pos.val 0 (by simp [Spec.run])
            rw [this]
            rfl

theorem fn_def_raw_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hD : ListSpec toks src .decorators compound.parse_decorators x)
    (hR : StmtSpec toks src .function_def_raw definition.parse_function_def_raw x)
    (hL : ∀ c, c.val + 1 = x.val →
      ListSpec toks src .type_params type_param.parse_type_params c)
    (hP : ∀ c, c.val + 1 = x.val → RuleSpec toks src .params parameter.parse_params c)
    (hE : ∀ c, c.val + 1 = x.val → RuleSpec toks src .expression expression.parse_expression c)
    (hF : ∀ c, c.val + 1 = x.val →
      RuleSpec toks src .func_type_comment definition.parse_func_type_comment c)
    (hB : ∀ c, c.val + 1 = x.val → ListSpec toks src .block compound.parse_block c) :
    RawSpecS toks src .function_def fnDefBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altS toks src seeds .function_def _ x pos s _ (fun n => ?_) hg hml hm hms
    (fn_def_alt toks src seeds hr pos x _ (Nat.le_refl _) hfit he hp hD hR hL hP hE hF hB)
  rw [chain_run _ _ .function_def pos.val [fdAlt0] (passAlt .function_def_raw) (fn_def_not_leftRec)
    (fn_def_body) n]
  rfl

theorem parse_function_def_step (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hD : ∀ c, c.val + 1 = b.val → ListSpec toks src .decorators compound.parse_decorators c)
    (hR : ∀ c, c.val + 1 = b.val →
      StmtSpec toks src .function_def_raw definition.parse_function_def_raw c)
    (hL : ∀ c, c.val + 2 = b.val →
      ListSpec toks src .type_params type_param.parse_type_params c)
    (hP : ∀ c, c.val + 2 = b.val → RuleSpec toks src .params parameter.parse_params c)
    (hE : ∀ c, c.val + 2 = b.val → RuleSpec toks src .expression expression.parse_expression c)
    (hF : ∀ c, c.val + 2 = b.val →
      RuleSpec toks src .func_type_comment definition.parse_func_type_comment c)
    (hB : ∀ c, c.val + 2 = b.val → ListSpec toks src .block compound.parse_block c) :
    StmtSpec toks src .function_def definition.parse_function_def b := by
  rw [parse_function_def_eq]
  exact desc_stmt_step toks src .function_def fnDefBody b
    (fun c hc => fn_def_raw_step toks src hr c (hD c hc) (hR c hc)
      (fun c' h' => hL c' (by scalar_tac)) (fun c' h' => hP c' (by scalar_tac)) (fun c' h' => hE c' (by scalar_tac))
      (fun c' h' => hF c' (by scalar_tac))
      (fun c' h' => hB c' (by scalar_tac)))


end seedbed_python.parser
