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

def typesClause : Slice U8 → Parser → Usize → Usize → Usize →
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) :=
  fun source state pos budget start => do
  let (r, state1) ← expression.parse_expressions source state start budget
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => let r1 ← no_match tree.NodeId
              ok (r1, state1)
    | some kinds =>
      let b ← parser.«at» state1 kinds.«end» token.TokenKind.Colon
      if b
      then
        let b1 ← compound.expression_ends_at state1 start kinds.«end»
        if b1
        then let r1 ← no_match tree.NodeId
             ok (r1, state1)
        else
          let i ← kinds.«end» + 1#usize
          compound.handler_body source state1 pos budget (some kinds.value, none, i)
      else let r1 ← no_match tree.NodeId
           ok (r1, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame
        error.ParseError) residual
    ok (r1, state1)

theorem types_clause_eq : compound.types_clause = typesClause := by
  funext source state pos budget start
  unfold compound.types_clause typesClause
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

theorem expression_ends_at_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (s : Parser) (start e : Usize) (hfit : SeedsFit .expression seeds start.val)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val) :
    compound.expression_ends_at s start e ⦃ b => b = true → ∃ t,
      Eventually (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] start.val .expression)
        (.ok t e.val) ⦄ := by
  have hseed : seeds .Expression start.val = none := SeedsFit.none_at hfit (fun h => Nat.lt_irrefl _ h)
  unfold compound.expression_ends_at
  step with memo_get_exact as ⟨m, hm1, hm2⟩
  cases m with
  | Unknown => simp
  | NoMatch => simp
  | Matched node q =>
    have hl : start.val < s.memo.val.length := by
      by_contra hc
      have := hm2 (by scalar_tac)
      cases this
    have he := hm.2 start.val hl .Expression
    rw [hseed, ← hm1 hl] at he
    obtain ⟨v, hsa, _⟩ := he
    simp only [WP.spec_ok]
    intro hq
    have hqe : q = e := by simpa using hq
    subst hqe
    exact ⟨.val (.node v), ev_run hsa⟩

theorem sq_last_ref_fail (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat)
    (N : Spec.Rule) (acc acc' : List (Spec.PTree Spec.Value)) (q : Nat)
    (h : SQ st src toks n [.ref N] acc q = some .fail) : SQ st src toks n [.ref N] acc' q = some .fail := by
  rw [SQ_ref] at h ⊢
  cases hr : Spec.run (Spec.grammar st) src toks n [] q N with
  | none => simp [hr] at h
  | some res => cases res <;> simp [hr, kont, SQ_nil] at h ⊢

theorem sq_types_skip (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (acc0 : List (Spec.PTree Spec.Value)) (q e : Nat) (t t' : Spec.PTree Spec.Value)
    (hk : Spec.kindAt toks e = some .Colon)
    (h1 : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] q .expression) (.ok t e))
    (_h2 : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] q .expressions) (.ok t' e))
    (hF : Eventually (fun n => SQ st src toks n [.ref .expression, .tok .Colon, .ref .block] acc0 q) .fail) :
    Eventually (fun n => SQ st src toks n [.tok .Colon, .ref .block] (acc0 ++ [t']) e) .fail := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨c, hc⟩ := hF
  refine ⟨max a c, fun n hn => ?_⟩
  have e1 : Spec.run (Spec.grammar st) src toks n [] q .expression = some (.ok t e) := ha n (le_trans (le_max_left _ _) hn)
  have e3 : SQ st src toks n [.ref .expression, .tok .Colon, .ref .block] acc0 q = some .fail :=
    hc n (le_trans (le_max_right _ _) hn)
  show SQ st src toks n [.tok .Colon, .ref .block] (acc0 ++ [t']) e = some .fail
  rw [SQ_ref, e1] at e3
  simp only [Option.bind_some, kont] at e3
  rw [SQ_tok] at e3 ⊢
  simp only [hk, ↓reduceIte] at e3 ⊢
  exact sq_last_ref_fail st src toks n .block _ _ _ e3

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

theorem types_clause_agree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (he : EndsEof toks) (R : Spec.Rule)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (start : Usize) (hstart : pos.val < start.val)
    (hstartlt : start.val < toks.val.length) (hfitE : SeedsFit .expressions seeds start.val) (hfitX : SeedsFit .expression seeds start.val)
    (hfitB : ∀ e, start.val < e → SeedsFit .block seeds e)
    (hE : RuleSpec st toks src .expressions expression.parse_expressions x) (hB : ListSpec st toks src .block compound.parse_block x)
    (acc0 : List (Spec.PTree Spec.Value)) (i : Nat)
    (hF0 : Eventually (fun n => SQ st (specSrc src) (specToks toks) n
      [.ref .expression, .tok .Colon, .ref .block] acc0 start.val) .fail)
    (hact : ∀ (ev : Spec.Node) (e : Nat) (bs : List Spec.Node) (p q : Nat),
      (Spec.grammar st).action (specSrc src) (specToks toks) R p q
        (.alt i (.seq (acc0 ++ [.val (.node ev), .tok e, .val (.nodes bs)]))) =
        .node (.exceptHandler (some ev) none bs (Spec.extra (specToks toks) p q)))
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    typesClause src s pos x start ⦃ r s' =>
      AltPostS st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n [.ref .expressions, .tok .Colon, .ref .block] acc0 start.val)
        f (fun nodes tr hit => ActQ st (specSrc src) (specToks toks) R pos.val nodes (.alt i tr) hit)
        s r s' ⦄ := by
  unfold typesClause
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
      | InvalidSyntax o => exact ev_ref_error st _ _ .expressions _ _ _ (ev_run g6)
      | TooDeep o =>
        exact ev_ref_none st _ _ .expressions _ _ _ _ (run_none_of_parseRule (parseRule_none_le st _ _ hf g6))
      | TooLarge => exact g6
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, ev_ref_fail st _ _ .expressions _ _ _ (ev_run g6)⟩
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
        step with expression_ends_at_spec st toks src seeds s1 start kind.«end» hfitX g5 as ⟨b2, hb2⟩
        split
        · rename_i hb2'
          obtain ⟨t', ht'⟩ := hb2 hb2'
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
          exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
            ev_ref_ok st _ _ .expressions _ _ _ _ _ hev
              (sq_types_skip st _ _ acc0 start.val kind.«end».val _ _ hk1 ht' hev hF0)⟩
        · rename_i hb2'
          step as ⟨i1, hi1⟩
          have hi1' : i1.val = kind.«end».val + 1 := hi1
          step with handler_body_agree st toks src seeds hr he R pos x f hf (some kind.value) none i1
            (hfitB _ (by scalar_tac)) (by rw [hi1']; exact hnext) (by scalar_tac)
            (some cv) none rfl hB (acc0 ++ [.val (.node cv), .tok kind.«end».val]) i
            (fun bs p e => by simpa using hact cv kind.«end».val bs p e)
            s1 g1 (by rw [g2.1]; exact hml) g5 g7 (MeansOpt.some hmv) as ⟨r2, s2, h2⟩
          refine AltPostS.lift g2 h2 (fun hA => ?_)
          rw [hi1'] at hA
          refine lift_ref st _ _ .expressions _ acc0 start.val kind.«end».val _ f hev ?_
          refine lift_tok st _ _ .Colon _ _ kind.«end».val f hk1 ?_
          simpa using hA
      · rename_i hb
        have hk1 := kindAt_of_not_at toks s1 kind.«end».val .Colon g1.1 (fun h => hb (hb1.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩,
          ev_ref_ok st _ _ .expressions _ _ _ _ _ hev (ev_tok_no st _ _ .Colon _ _ _ hk1)⟩


end seedbed_python.parser
