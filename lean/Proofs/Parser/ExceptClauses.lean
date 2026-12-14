import Proofs.Parser.HandlerBody
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def colonClause (fN : RuleFn) : Slice U8 → Parser → Usize → Usize → Usize →
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) :=
  fun source state pos budget start => do
  let (r, state1) ← fN source state start budget
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => let r1 ← no_match tree.NodeId
              ok (r1, state1)
    | some kind =>
      let b ← parser.«at» state1 kind.«end» token.TokenKind.Colon
      if b
      then
        let i ← kind.«end» + 1#usize
        compound.handler_body source state1 pos budget (some kind.value, none, i)
      else let r1 ← no_match tree.NodeId
           ok (r1, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame
        error.ParseError) residual
    ok (r1, state1)

theorem type_clause_eq : compound.type_clause = colonClause expression.parse_expression := by
  funext source state pos budget start
  unfold compound.type_clause colonClause
  rfl

theorem types_clause_eq : compound.types_clause = colonClause expression.parse_expressions := by
  funext source state pos budget start
  unfold compound.types_clause colonClause
  rfl

theorem AltPostS.lift {st : Spec.Stubs} {toks : alloc.vec.Vec token.Token} {src : Slice U8}
    {seeds : Seeds} {pos : Usize} {F F' : Nat → Option (Spec.Res Spec.Value)} {f : Nat}
    {Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {s : Parser}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError} {s' s0 : Parser}
    (hgr : Grow s0 s)
    (h : AltPostS st toks src seeds pos F f Q s r s')
    (hA : Agree F f (Q (viewOf s')) (viewOf s').Big r →
      Agree F' f (Q (viewOf s')) (viewOf s').Big r) :
    AltPostS st toks src seeds pos F' f Q s0 r s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  exact ⟨a1, hgr.trans a2, a3, a4, a5, hA a6⟩

theorem colon_clause_agree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (R N : Spec.Rule) (fN : RuleFn)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (start : Usize) (hstart : pos.val < start.val)
    (hstartlt : start.val < toks.val.length) (hfitE : SeedsFit N seeds start.val)
    (hfitB : ∀ e, start.val < e → SeedsFit .block seeds e)
    (hE : RuleSpec st toks src N fN x) (hB : ListSpec st toks src .block compound.parse_block x)
    (acc0 : List (Spec.PTree Spec.Value)) (i : Nat)
    (hact : ∀ (ev : Spec.Node) (e : Nat) (bs : List Spec.Node) (p q : Nat),
      (Spec.grammar st).action (specSrc src) (specToks toks) R p q
        (.alt i (.seq (acc0 ++ [.val (.node ev), .tok e, .val (.nodes bs)]))) =
        .node (.exceptHandler (some ev) none bs (Spec.extra (specToks toks) p q)))
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    colonClause fN src s pos x start ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n [.ref N, .tok .Colon, .ref .block] acc0 start.val)
        f (fun nodes tr hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt i tr) hit)
        s r s' ⦄ := by
  unfold colonClause
  step with hE seeds s start he hfitE hg hstartlt hml hm hms as ⟨r1, s1, hh⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hh
  step as ⟨cf, hcf⟩
  cases cf with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf
      subst hcf
      step*
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o => exact ev_ref_error st _ _ N _ _ _ (ev_run g6)
      | TooDeep o =>
        exact ev_ref_none st _ _ N _ _ _ _ (run_none_of_parseRule (parseRule_none_le st _ _ hf g6))
      | TooLarge => exact g6
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, ev_ref_fail st _ _ N _ _ _ (ev_run g6)⟩
    | some kind =>
      simp only []
      obtain ⟨cv, hsa, hmv⟩ := g6
      obtain ⟨g31, g32, g33⟩ := g3
      obtain ⟨hs0, hs1, hs2⟩ := g4
      have hev := ev_run hsa
      step with at_kind_spec s1 kind.«end» .Colon
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hb1.mp hb
        have hk1 := kindAt_of_at toks s1 kind.«end».val .Colon g1.1 hlt hkk
        have hnext := next_lt_at he g1.1 hlt hkk (by simp)
        step as ⟨i1, hi1⟩
        have hi1' : i1.val = kind.«end».val + 1 := hi1
        step with handler_body_agree st toks src seeds hr he R pos x f hf (some kind.value) none i1
          (hfitB _ (by scalar_tac)) (by rw [hi1']; exact hnext) (by scalar_tac)
          (some cv) none rfl hB (acc0 ++ [.val (.node cv), .tok kind.«end».val]) i
          (fun bs p e => by simpa using hact cv kind.«end».val bs p e)
          s1 g1 (by rw [g2.1]; exact hml) g5 g7 (MeansOpt.some hmv) as ⟨r2, s2, h2⟩
        refine AltPostS.lift g2 h2 (fun hA => ?_)
        rw [hi1'] at hA
        refine lift_ref st _ _ N _ acc0 start.val kind.«end».val _ f hev ?_
        refine lift_tok st _ _ .Colon _ _ kind.«end».val f hk1 ?_
        simpa using hA
      · rename_i hb
        have hk1 := kindAt_of_not_at toks s1 kind.«end».val .Colon g1.1 (fun h => hb (hb1.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
          ev_ref_ok st _ _ N _ _ _ _ _ hev (ev_tok_no st _ _ .Colon _ _ _ hk1)⟩

end seedbed_python.parser
