import Proofs.Parser.DefinitionClassArgs
import Proofs.Parser.TypeAliasAlt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def classAlt : Spec.Peg Spec.Rule :=
  .seq [.tok .KwClass, .tok .Name, .opt (.ref .type_params), .opt (.seq classGroup), .tok .Colon,
    .ref .block]

theorem class_body (st : Spec.Stubs) : (Spec.grammar st).body .class_def_raw =
    .choice ([] ++ [classAlt]) := rfl

theorem class_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .class_def_raw = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

def decOf (ds : List Spec.Node) : Spec.Node → Spec.Node
  | .classDef a b c d _ e f => .classDef a b c d ds e f
  | n => n

def ClassQ (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (pos : Nat) (ds : List Spec.Node)
    (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId) : Prop :=
  ∃ n, (Spec.grammar st).action src toks .class_def_raw pos hit.«end».val (.alt 0 t) = .node n ∧
    Means nodes hit.value (decOf ds n)

theorem class_actions (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q a b c : Nat)
    (optT optG : Spec.PTree Spec.Value) (tvs bs ks body : List Spec.Node)
    (hT : Spec.orelseOf optT = some tvs) (hG : Spec.classArgumentsOf optG = some (bs, ks)) :
    (Spec.grammar st).action src toks .class_def_raw p q
      (.alt 0 (.seq [.tok a, .tok b, optT, optG, .tok c, .val (.nodes body)])) =
        .node (.classDef (Spec.tokSpan toks b) bs ks body [] tvs (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.classDefRawAction, hT, hG]

def classTail (source : Slice U8) (state2 : Parser) (t : token.Token)
    (type_params : alloc.vec.Vec tree.NodeId) (arguments : definition.ClassArguments)
    (colon pos x : Usize) (decorators : Slice tree.NodeId) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let b2 ← parser.«at» state2 colon token.TokenKind.Colon
  if b2
  then
    let i2 ← colon + 1#usize
    let (r2, state3) ← compound.parse_block source state2 i2 x
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      match val2 with
      | none =>
        let r3 ← no_match tree.NodeId
        ok (r3, state3)
      | some body =>
        definition.finish_class state3
          { «name» := t.range, bases := arguments.bases, keywords := arguments.keywords,
            type_params, body := body.value } decorators (pos, body.«end»)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r3, state3)
  else
    let r2 ← no_match tree.NodeId
    ok (r2, state2)

theorem class_tail_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .class_def_raw seeds pos.val) (he : EndsEof toks)
    (hB : ListSpec st toks src .block compound.parse_block x)
    (s s2 : Parser) (t : token.Token) (i colon : Usize)
    (type_params : alloc.vec.Vec tree.NodeId) (arguments : definition.ClassArguments)
    (decs : Slice tree.NodeId) (bvs kvs tvs dv : List Spec.Node) (optT optG : Spec.PTree Spec.Value)
    (hpos : pos.val ≤ colon.val) (hti : i.val < toks.val.length)
    (htr : t.range = (toks.val[i.val]'hti).range)
    (hg2 : Good toks s2) (hgr : Grow s s2) (hml : s2.memo.val.length = toks.val.length)
    (hmem : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val)
    (hms : MemoSolid toks s2.memo.val)
    (hmb : MeansAll (viewOf s2) arguments.bases.val bvs)
    (hmk : MeansAll (viewOf s2) arguments.keywords.val kvs)
    (hmt : MeansAll (viewOf s2) type_params.val tvs) (hmd : MeansAll (viewOf s2) decs.val dv)
    (hact : ∀ q bs, (Spec.grammar st).action (specSrc src) (specToks toks) .class_def_raw pos.val q
      (.alt 0 (.seq [.tok pos.val, .tok i.val, optT, optG, .tok colon.val, .val (.nodes bs)])) =
        .node (.classDef (Spec.tokSpan (specToks toks) i.val) bvs kvs bs [] tvs
          (Spec.extra (specToks toks) pos.val q))) :
    classTail src s2 t type_params arguments colon pos x decs ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n [.tok .Colon, .ref .block]
          [.tok pos.val, .tok i.val, optT, optG] colon.val) f
        (ClassQ st (specSrc src) (specToks toks) pos.val dv) s r s' ⦄ := by
  have ht2 := hg2.1
  unfold classTail
  step with at_kind_spec s2 colon .Colon
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b2, hb2⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hb2.mp hb
    have hk := kindAt_of_at toks s2 colon.val .Colon ht2 hlt hkk
    have hnx := next_lt_at he ht2 hlt hkk (by simp)
    step as ⟨i2, hi2⟩
    step with hB seeds s2 i2 he (SeedsFit.later hfit (by scalar_tac)) hg2 (by scalar_tac) hml hmem hms
      as ⟨r2, s3, h2⟩
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h2
    rw [hi2] at c6
    step as ⟨cf2, hcf2⟩
    cases cf2 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf2
        subst hcf2
        step*
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨c1, hgr.trans c2, trivial, trivial, trivial,
          lift_tok st _ _ _ _ _ _ _ hk (lcl_err st toks src _ _ _ _ hf _ _ _ _ c6)⟩
    | Continue val2 =>
      simp only [unbranch] at hcf2
      subst hcf2
      cases val2 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨c1, hgr.trans c2, trivial, trivial, ⟨c5, c7⟩,
          ev_tok_yes st _ _ .Colon _ _ colon.val hk (ev_ref_fail st _ _ .block _ _ _ (ev_run c6))⟩
      | some body =>
        simp only []
        obtain ⟨vs, hsa, hmbody⟩ := c6
        obtain ⟨c31, c32, c33, c34⟩ := c3
        have hgrow23 : Grow s2 s3 := c2
        step with finish_class_spec toks hr s3
          { «name» := t.range, bases := arguments.bases, keywords := arguments.keywords, type_params,
            body := body.value } decs pos body.«end» bvs kvs vs dv tvs c1 c32 (hmb.grow c2.2)
          (hmk.grow c2.2) (by simpa [alloc.vec.Vec.deref] using hmbody) (hmd.grow c2.2) (hmt.grow c2.2)
          as ⟨r3, s4, f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hbig⟩ | ⟨id, rfl, hid, hmean⟩
        · exact ⟨f1, hgr.trans (c2.trans f2), trivial, trivial, trivial, hbig⟩
        · refine ⟨f1, hgr.trans (c2.trans f2), ⟨by scalar_tac, c32, hid⟩, c4,
            ⟨by rw [f3]; exact MemoCorrect.grow c5 f2.2, by rw [f3]; exact c7⟩,
            .seq [.tok pos.val, .tok i.val, optT, optG, .tok colon.val, .val (.nodes vs)], ?_,
            _, hact _ _, ?_⟩
          · refine ev_tok_yes st _ _ .Colon _ _ colon.val hk ?_
            exact ev_ref_ok st _ _ .block _ _ _ _ _ (ev_run hsa) (eventually_const (fun n => by simp [SQ_nil]))
          · rw [tokSpan_spec toks i.val hti]
            have hnm : specSpan (t.range) = specSpan (toks.val[i.val]'hti).range := by rw [htr]
            simp only [decOf]
            rw [hnm] at hmean
            exact hmean
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    have hk' := kindAt_of_not_at toks s2 colon.val .Colon ht2 (fun h => hb (hb2.mpr h))
    exact ⟨hg2, hgr, trivial, trivial, ⟨hmem, hms⟩, ev_tok_no st _ _ .Colon _ _ colon.val hk'⟩

end seedbed_python.parser
