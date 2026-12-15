import Proofs.Parser.MaybeSeqSolid
import Proofs.Parser.TupleItems
import Proofs.Parser.PatternsSolid
import Proofs.Parser.CompClauses
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev osItems : List (Spec.Peg Spec.Rule) :=
  [.ref .maybe_star_pattern, .tok .Comma, .opt (.ref .maybe_sequence_pattern)]

def openSeqBody : ListFn := fun source state pos val => do
  let (r1, state1) ← pattern.parse_maybe_star_pattern source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | none => do
      let r2 ← parser.no_match (alloc.vec.Vec tree.NodeId)
      ok (r2, state1)
    | some first => do
      let b ← parser.«at» state1 first.«end» token.TokenKind.Comma
      if b
      then do
        let i ← first.«end» + 1#usize
        let (r2, state2) ← pattern.parse_maybe_sequence_pattern source state1 i val
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          match val2 with
          | none => do
            let v ← action.singleton_seq first.value
            let r3 ← parser.matched v i
            ok (r3, state2)
          | some rest => do
            let s := alloc.vec.Vec.deref rest.value
            let v ← action.seq_insert_in_front first.value s
            let r3 ← parser.matched v rest.«end»
            ok (r3, state2)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r3 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option (Hit (alloc.vec.Vec tree.NodeId))) (core.convert.FromSame error.ParseError) residual
          ok (r3, state2)
      else do
        let r2 ← parser.no_match (alloc.vec.Vec tree.NodeId)
        ok (r2, state1)
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit (alloc.vec.Vec tree.NodeId))) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_open_sequence_pattern_eq :
    pattern.parse_open_sequence_pattern = viaDescendL openSeqBody := by
  funext src s pos x
  unfold pattern.parse_open_sequence_pattern viaDescendL openSeqBody
  rfl

def OSAgree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (q f : Nat) (nodes : View) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError → Prop
  | .Ok none => Eventually (fun n => SQ st (specSrc src) (specToks toks) n osItems [] q) .fail
  | .Ok (some hit) => q < hit.«end».val ∧
      ((∃ y c, Eventually (fun n => SQ st (specSrc src) (specToks toks) n osItems [] q)
          (.ok (.seq [.val (.node y), .tok c, .opt none]) hit.«end».val) ∧
          MeansAll nodes hit.value.val [y]) ∨
       (∃ y zs c, Eventually (fun n => SQ st (specSrc src) (specToks toks) n osItems [] q)
          (.ok (.seq [.val (.node y), .tok c, .opt (some (.val (.nodes zs)))]) hit.«end».val) ∧
          MeansAll nodes hit.value.val (y :: zs)))
  | .Err e => Agree (fun n => SQ st (specSrc src) (specToks toks) n osItems [] q) f (fun _ _ => True)
      nodes.Big (.Err e)

theorem open_seq_items_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (hr : Room toks)
    (x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hS : RuleSpec st toks src .maybe_star_pattern pattern.parse_maybe_star_pattern x)
    (hL : ListSpec st toks src .maybe_sequence_pattern pattern.parse_maybe_sequence_pattern x)
    (hLS : MaybeSeqSolid toks src st x)
    (seeds : Seeds) (s : Parser) (q : Usize) (he : EndsEof toks)
    (hfit : SeedsFit .maybe_star_pattern seeds q.val) (hg : Good toks s) (hq : q.val < toks.val.length)
    (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    openSeqBody src s q x ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOkL toks q s' r ∧ SolidEndL toks r ∧
      IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val ∧
        MemoSolid toks s'.memo.val) ∧ OSAgree st toks src q.val f (viewOf s') r ⦄ := by
  unfold openSeqBody
  step with hS seeds s q he hfit hg hq hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h1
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
      exact ⟨g1, g2, trivial, trivial, trivial, lcn_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
      exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, ev_ref_fail st _ _ .maybe_star_pattern [.tok .Comma, .opt (.ref .maybe_sequence_pattern)]
        [] q.val (ev_run g6)⟩
    | some first =>
      simp only []
      obtain ⟨y, hsa, hmv⟩ := g6
      obtain ⟨g31, g32, g33⟩ := g3
      step with at_kind_spec s1 first.«end» .Comma
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨b1, hb1⟩
      split
      · rename_i hbb1
        obtain ⟨hlt1, hk1⟩ := hb1.mp hbb1
        have hk1' := kindAt_of_at toks s1 first.«end».val .Comma g1.1 hlt1 hk1
        have hnext := next_lt_at he g1.1 hlt1 hk1 (by simp)
        step as ⟨i, hi⟩
        have hi' : i.val = first.«end».val + 1 := hi
        step with WP.spec_and (hL seeds s1 i he (SeedsFit.later hfit (by scalar_tac)) g1 (by rw [hi']; exact hnext)
          (by rw [g2.1]; exact hml) g5 g7) (hLS seeds s1 i he (SeedsFit.later hfit (by scalar_tac)) g1
          (by rw [hi']; exact hnext) (by rw [g2.1]; exact hml) g5 g7) as ⟨r2, s2, h2, hsol⟩
        obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h2
        rw [hi'] at c6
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
            refine ⟨c1, g2.trans c2, trivial, trivial, trivial, ?_⟩
            exact lift_ref_tok st _ _ .maybe_star_pattern .Comma [.opt (.ref .maybe_sequence_pattern)] [] q.val
              first.«end».val (.val (.node y)) f (ev_run hsa) hk1'
              (lco_err st toks src _ _ _ _ hf _ _ _ _ c6)
        | Continue val1 =>
          simp only [unbranch] at hcf1
          subst hcf1
          cases val1 with
          | none =>
            simp only []
            step with singleton_seq_content first.value as ⟨v, hv⟩
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (some _)›
            have e0 : i.val - 1 = first.«end».val := by scalar_tac
            have hlt1' : first.«end».val < toks.val.length := by rw [← g1.1]; exact hlt1
            have hkt : (toks.val[first.«end».val]).kind = .Comma := by
              have := g1.1
              subst this
              exact hk1
            refine ⟨c1, g2.trans c2, ⟨by scalar_tac, by scalar_tac, Or.inr (by simp [hv]), fun id hid => ?_⟩,
              ⟨by scalar_tac, by scalar_tac, by simp only [e0, hkt, Spec.isLayoutKind]⟩, ⟨c5, c7⟩,
              by scalar_tac, Or.inl ⟨y, first.«end».val, ?_, ?_⟩⟩
            · simp only [hv, List.mem_singleton] at hid
              subst hid
              exact Nat.lt_of_lt_of_le g33 c2.2.1.length_le
            · simp only [hi']
              exact lift_ref_tok_ev st _ _ .maybe_star_pattern .Comma [.opt (.ref .maybe_sequence_pattern)] []
                q.val first.«end».val (.val (.node y)) (ev_run hsa) hk1'
                (opt_ref_fail st _ _ .maybe_sequence_pattern [] ([] ++ [.val (.node y), .tok first.«end».val])
                  (first.«end».val + 1) (ev_run c6) (eventually_const (fun n => by simp [SQ_nil])))
            · simp only [hv]
              exact MeansAll.single (hmv.grow c2.2)
          | some rest =>
            simp only []
            obtain ⟨zs, hsa2, hmv2⟩ := c6
            obtain ⟨d1, d2, d3, d4⟩ := c3
            have hcap : (alloc.vec.Vec.deref rest.value).length + 1 ≤ Usize.max := by
              have : rest.value.val.length ≤ toks.val.length := by
                rcases d3 with h | h <;> scalar_tac
              have := hr.2
              simp only [vec_deref_length]
              scalar_tac
            step with seq_insert_in_front_content first.value (alloc.vec.Vec.deref rest.value) hcap as ⟨v, hv⟩
            step*
            obtain rfl := ‹_ = core.result.Result.Ok (some _)›
            have hlt1' : first.«end».val < toks.val.length := by rw [← g1.1]; exact hlt1
            have hpl : q.val ≤ (specToks toks).length := by
              simp only [specToks, List.length_map]
              exact Nat.le_of_lt hq
            have hadv1 : q.val < first.«end».val := specAns_adv st _ _ .maybe_star_pattern q.val _ _ rfl hpl hsa
            have hpl2 : i.val ≤ (specToks toks).length := by
              simp only [specToks, List.length_map]
              scalar_tac
            have hadv2 : i.val < rest.«end».val := by rw [hi']; exact specAns_adv st _ _ .maybe_sequence_pattern (first.«end».val + 1) _ _ rfl (by rw [← hi']; exact hpl2) hsa2
            have hlen : v.val.length = rest.value.val.length + 1 := by
              simp [hv, alloc.vec.Vec.deref]
            simp only [SolidEndL] at hsol
            refine ⟨c1, g2.trans c2, ⟨by scalar_tac, by scalar_tac, Or.inl (by
                rcases d3 with h | h <;> scalar_tac), fun id hid => ?_⟩,
              hsol, ⟨c5, c7⟩, by scalar_tac, Or.inr ⟨y, zs, first.«end».val, ?_, ?_⟩⟩
            · simp only [hv, List.mem_cons, alloc.vec.Vec.deref] at hid
              rcases hid with rfl | hid
              · exact Nat.lt_of_lt_of_le g33 c2.2.1.length_le
              · exact d4 id (by simpa using hid)
            · exact lift_ref_tok_ev st _ _ .maybe_star_pattern .Comma [.opt (.ref .maybe_sequence_pattern)] []
                q.val first.«end».val (.val (.node y)) (ev_run hsa) hk1'
                (opt_ref_ok st _ _ .maybe_sequence_pattern [] ([] ++ [.val (.node y), .tok first.«end».val])
                  (first.«end».val + 1) rest.«end».val (.val (.nodes zs)) (ev_run hsa2)
                  (eventually_const (fun n => by simp [SQ_nil])))
            · have hc := MeansAll.cons2 (hmv.grow c2.2) hmv2
              simpa [hv, alloc.vec.Vec.deref] using hc
      · rename_i hbb1
        have hk1' := kindAt_of_not_at toks s1 first.«end».val .Comma g1.1 (fun h => hbb1 (hb1.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lift_ref_no st _ _ .maybe_star_pattern .Comma
          [.opt (.ref .maybe_sequence_pattern)] [] q.val first.«end».val (.val (.node y)) (ev_run hsa) hk1'⟩


def openSeqAlt : Spec.Peg Spec.Rule := .seq osItems

theorem open_seq_body (st : Spec.Stubs) : (Spec.grammar st).body .open_sequence_pattern =
    .choice ([] ++ [openSeqAlt]) := rfl

theorem open_seq_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .open_sequence_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem open_seq_action_one (st : Spec.Stubs) (toks : List Spec.Tok) (p q c : Nat) (y : Spec.Node) :
    (Spec.grammar st).action src toks .open_sequence_pattern p q
      (.alt 0 (.seq [.val (.node y), .tok c, .opt none])) = .nodes [y] := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.openSequencePatternAction]

theorem open_seq_action_many (st : Spec.Stubs) (toks : List Spec.Tok) (p q c : Nat) (y : Spec.Node)
    (zs : List Spec.Node) :
    (Spec.grammar st).action src toks .open_sequence_pattern p q
      (.alt 0 (.seq [.val (.node y), .tok c, .opt (some (.val (.nodes zs)))])) = .nodes (y :: zs) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.openSequencePatternAction]

theorem open_seq_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .maybe_star_pattern seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hS : RuleSpec st toks src .maybe_star_pattern pattern.parse_maybe_star_pattern x)
    (hL : ListSpec st toks src .maybe_sequence_pattern pattern.parse_maybe_sequence_pattern x)
    (hLS : MaybeSeqSolid toks src st x) :
    AltSpecV st toks src seeds pos openSeqBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n openSeqAlt) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) .open_sequence_pattern pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  refine WP.spec_mono (open_seq_items_spec st toks src hr x f hf hS hL hLS seeds s pos he hfit hg hp hml hm hms) ?_
  rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  refine ⟨a1, a2, a3, ?_, a5, ?_⟩
  · match r, a4 with
    | .Ok (some hit), h => exact notEof_of_solid h
    | .Ok none, _ => trivial
    | .Err _, _ => trivial
  · match r, a6 with
    | .Ok none, h => exact h
    | .Ok (some hit), ⟨hlt, h⟩ =>
      rcases h with ⟨y, c, hev, hmv⟩ | ⟨y, zs, c, hev, hmv⟩
      · exact ⟨_, hev, [y], open_seq_action_one st _ _ _ c y, hmv⟩
      · exact ⟨_, hev, y :: zs, open_seq_action_many st _ _ _ c y zs, hmv⟩
    | .Err e, h => cases e <;> exact h

theorem open_seq_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : RuleSpec st toks src .maybe_star_pattern pattern.parse_maybe_star_pattern x)
    (hL : ListSpec st toks src .maybe_sequence_pattern pattern.parse_maybe_sequence_pattern x)
    (hLS : MaybeSeqSolid toks src st x) :
    RawSpecL st toks src .open_sequence_pattern openSeqBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altV st toks src seeds .open_sequence_pattern _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specV st toks src seeds pos x _ _ _ 0 _
      (open_seq_alt st toks src seeds pos x _ (by scalar_tac) (SeedsFit.lower hfit (by decide)) he hp hr hS hL hLS))
  rw [chain_run st _ _ .open_sequence_pattern pos.val [] openSeqAlt
    (open_seq_not_leftRec st) (open_seq_body st) n]
  rfl

theorem parse_open_sequence_pattern_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token)
    (src : Slice U8) (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .maybe_star_pattern pattern.parse_maybe_star_pattern c)
    (hL : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .maybe_sequence_pattern pattern.parse_maybe_sequence_pattern c)
    (hLS : ∀ c, c.val + 1 = b.val → MaybeSeqSolid toks src st c) :
    ListSpec st toks src .open_sequence_pattern pattern.parse_open_sequence_pattern b := by
  rw [parse_open_sequence_pattern_eq]
  exact desc_list_step st toks src .open_sequence_pattern openSeqBody b
    (fun c hc => open_seq_raw_step st toks src hr c (hS c hc) (hL c hc) (hLS c hc))

theorem open_seq_solid_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .maybe_star_pattern pattern.parse_maybe_star_pattern c)
    (hL : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .maybe_sequence_pattern pattern.parse_maybe_sequence_pattern c)
    (hLS : ∀ c, c.val + 1 = b.val → MaybeSeqSolid toks src st c) :
    OpenSeqSolid toks src st b := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [parse_open_sequence_pattern_eq]
  by_cases hb : b.val = 0
  · refine WP.spec_mono (viaDescendL_zero openSeqBody src s pos b hb) ?_
    rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩
    exact trivial
  · refine viaDescendL_pos openSeqBody src s pos b (by scalar_tac) (fun y hy => ?_)
    refine WP.spec_mono (open_seq_items_spec st toks src hr y (y.val / 2) (Nat.le_refl _) (hS y hy) (hL y hy)
      (hLS y hy) seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms) ?_
    rintro ⟨r, s1⟩ ⟨_, _, _, h, _⟩
    exact h

end seedbed_python.parser
