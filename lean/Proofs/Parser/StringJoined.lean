import Proofs.Parser.StringValues
import Proofs.Parser.StringContent
import Proofs.Parser.ListRepeat
import Proofs.Parser.CompClauses
import Proofs.Parser.PrimaryCalls
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem means_constant {v : View} {id : tree.NodeId} {lit0 : tree.Literal} {uni : Option tree.Literal}
    {r : text.TextRange} {n : Spec.Node}
    (hn : v.nodes[id.val]? = some ⟨.Expr (.Constant lit0 uni), r⟩) (hm : Means v id n) :
    ∃ c, constantOf lit0.kind = some c ∧ n = .constant c (specSpan r) := by
  obtain ⟨k, hk⟩ := hm
  cases k with
  | zero => simp [meaning] at hk
  | succ k =>
    simp only [meaning, hn] at hk
    cases hc : constantOf lit0.kind with
    | none => simp [hc] at hk
    | some c =>
      simp only [hc, Option.map_some, Option.some.injEq] at hk
      exact ⟨c, rfl, hk.symm⟩

theorem means_joined {v : View} {id : tree.NodeId} {l : tree.NodeList} {r : text.TextRange}
    {n : Spec.Node}
    (hn : v.nodes[id.val]? = some ⟨.Expr (.JoinedStr l), r⟩) (hm : Means v id n) :
    ∃ vs, n = .ext "JoinedStr" vs (specSpan r) ∧
      MeansAll v ((v.lists.drop l.start.val).take l.len.val) vs := by
  obtain ⟨k, hk⟩ := hm
  cases k with
  | zero => simp [meaning] at hk
  | succ k =>
    simp only [meaning, hn] at hk
    cases hs : slice v.lists l.start.val l.len.val with
    | none => simp [hs] at hk
    | some ids =>
      simp only [hs, Option.bind_some] at hk
      cases hq : ids.mapM (meaning v k) with
      | none => simp [hq] at hk
      | some vs =>
        simp only [hq, Option.map_some, Option.some.injEq] at hk
        have hids : ids = (v.lists.drop l.start.val).take l.len.val := by
          unfold slice at hs
          split at hs
          · exact (Option.some.inj hs).symm
          · cases hs
        refine ⟨vs, hk.symm, k, fun K' hK' => ?_⟩
        rw [← hids]
        exact listMapM_le (fun a => meaning_le_gen (View.Sub.refl v) k K' hK' a) ids vs hq

syntax "fin_other" : tactic
macro_rules
  | `(tactic| fin_other) => `(tactic| (refine ⟨fun c sp heq => ?_, fun vs sp heq => ?_⟩ <;> subst heq <;>
      simp_all [Option.bind_eq_some_iff, Option.map_eq_some_iff]))

theorem means_other {v : View} {id : tree.NodeId} {n : Spec.Node}
    (hs : ShapeIs v id .Other) (hm : Means v id n) :
    (∀ c sp, n ≠ .constant c sp) ∧ (∀ vs sp, n ≠ .ext "JoinedStr" vs sp) := by
  obtain ⟨k, hk⟩ := hm
  obtain ⟨h1, h2⟩ := hs
  cases k with
  | zero => simp [meaning] at hk
  | succ k =>
    unfold meaning at hk
    cases hn : v.nodes[id.val]? with
    | none => simp [hn] at hk
    | some nd =>
      obtain ⟨kind, rng⟩ := nd
      simp only [hn] at hk
      cases kind with
      | Expr e =>
        cases e with
        | Constant lit uni => exact absurd hn (h1 lit uni rng)
        | JoinedStr l => exact absurd hn (h2 l rng)
        | _ => fin_other
      | Mod m => cases m; all_goals fin_other
      | Stmt m => cases m; all_goals fin_other
      | TypeParam m => cases m; all_goals fin_other
      | Pattern m => cases m; all_goals fin_other
      | _ => fin_other


theorem node_values_other (src : List Nat) (raw : Bool) (vs : List Spec.Node) (n : Spec.Node)
    (h1 : ∀ c sp, n ≠ .constant c sp) (h2 : ∀ vs sp, n ≠ .ext "JoinedStr" vs sp) :
    Spec.nodeValues src raw vs n = vs ++ [n] := by
  cases n with
  | constant c sp => exact absurd rfl (h1 c sp)
  | ext k ch sp =>
    by_cases hk : k = "JoinedStr"
    · subst hk; exact absurd rfl (h2 ch sp)
    · simp [Spec.nodeValues]
  | _ => simp [Spec.nodeValues]

theorem trimmed_literal_eq (source : Slice U8) (literal : tree.Literal) (raw : Bool) :
    string.trimmed_literal source literal raw ⦃ r =>
      match r with
      | none => Spec.trimmedRange (specSrc source) (specSpan literal.range) raw = specSpan literal.range
      | some t => specSpan t.range = Spec.trimmedRange (specSrc source) (specSpan literal.range) raw ∧
          t.kind = literal.kind ⦄ := by
  unfold string.trimmed_literal
  step with trimmed_range_eq source literal.range raw as ⟨range, hr⟩
  split
  · rename_i he
    simp only [WP.spec_ok]
    have he' : (Spec.trimmedRange (specSrc source) (specSpan literal.range) raw).stop =
        (specSpan literal.range).stop := by
      rw [← hr]
      simp [specSpan, he]
    unfold Spec.trimmedRange at he' ⊢
    dsimp only at he' ⊢
    split at he'
    · rename_i hc
      simp at hc
      simp at he'
      scalar_tac
    · rename_i hn
      simp [hn]
  · simp only [WP.spec_ok]
    refine ⟨hr, ?_⟩
    trivial


theorem str_constant_means (l : View) (id : tree.NodeId) (lit : tree.Literal) (uni : Option tree.Literal)
    (c : Spec.Constant) (hid : id.val = l.nodes.length) (hk : constantOf lit.kind = some c) :
    Means (l.push ⟨.Expr (.Constant lit uni), lit.range⟩) id (.constant c (specSpan lit.range)) := by
  refine ⟨1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hk]
  rfl

theorem fill_lists_loop_memo (h32 : U32.max < Usize.max) (s : Parser) (filler : tree.NodeId) (count index : Usize) :
    string.fill_lists_loop s filler count index ⦃ r s' => s'.memo = s.memo ∧ ∀ e, r = .Err e → e = .TooLarge ⦄ := by
  unfold string.fill_lists_loop
  dsimp only
  split
  · step as ⟨r, hr1, hr2⟩
    cases r with
    | Ok x =>
      simp only []
      have hle : s.arena.lists.len.val ≤ U32.max := by
        by_contra hc'
        have h2 := hr2 (by scalar_tac)
        cases h2
      step as ⟨v, hv⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨i1, hi1⟩
      step with fill_lists_loop_memo h32 ({ s with arena := { s.arena with lists := v } } : Parser) filler count i1
        as ⟨r2, s2, h, h2'⟩
      exact ⟨h, h2'⟩
    | Err e => simp [WP.spec_ok, WP.uncurry']
  · simp [WP.spec_ok, WP.uncurry']
termination_by count.val - index.val
decreasing_by scalar_decr_tac

theorem fill_lists_memo (h32 : U32.max < Usize.max) (s : Parser) (filler : tree.NodeId) (count : Usize) :
    string.fill_lists s filler count ⦃ r s' => s'.memo = s.memo ∧ ∀ e, r = .Err e → e = .TooLarge ⦄ := by
  unfold string.fill_lists
  exact fill_lists_loop_memo h32 s filler count 0#usize

theorem room_for_second (h32 : U32.max < Usize.max) (s s1 : Parser) (filler : tree.NodeId) (extra : Usize)
    (h1 : s1.memo = s.memo) :
    (do
      let (r1, state2) ← string.fill_lists s1 filler extra
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Err error.ParseError.TooLarge, state2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame error.ParseError) residual
        ok (r2, state2)) ⦃ r s' => s'.memo = s.memo ∧ ∀ e, r = .Err e → e = .TooLarge ⦄ := by
  step with fill_lists_memo h32 s1 filler extra as ⟨r2, s2, k1, k2⟩
  step as ⟨cf2, hcf2⟩
  cases cf2 with
  | Continue u2 =>
    simp only [WP.spec_ok, WP.uncurry']
    exact ⟨k1.trans h1, fun e he => by cases he; rfl⟩
  | Break res =>
    cases res with
    | Ok x => exact nomatch x
    | Err e0 =>
      have e1 : r2 = .Err e0 := by simpa [unbranch] using hcf2
      step as ⟨r3, hr3⟩
      simp only [resErr] at hr3
      simp only [hr3]
      exact ⟨k1.trans h1, fun e he => by cases he; exact k2 e0 e1⟩

theorem room_for_both (h32 : U32.max < Usize.max) (s : Parser) (filler : tree.NodeId) (length extra : Usize) :
    (do
      let (r, state1) ← string.fill_lists s filler length
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r1, state2) ← string.fill_lists state1 filler extra
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Err error.ParseError.TooLarge, state2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame error.ParseError) residual
          ok (r2, state2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame error.ParseError) residual
        ok (r1, state1)) ⦃ r s' => s'.memo = s.memo ∧ ∀ e, r = .Err e → e = .TooLarge ⦄ := by
  step with fill_lists_memo h32 s filler length as ⟨r, s1, h1, h1'⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue u => exact room_for_second h32 s s1 filler extra h1
  | Break res =>
    cases res with
    | Ok x => exact nomatch x
    | Err e0 =>
      have e1 : r = .Err e0 := by simpa [unbranch] using hcf
      step as ⟨r3, hr3⟩
      simp only [resErr] at hr3
      simp only [hr3]
      exact ⟨h1, fun e he => by cases he; exact h1' e0 e1⟩

theorem room_for_memo (h32 : U32.max < Usize.max) (s : Parser) (filler : tree.NodeId) (length extra : Usize) :
    string.room_for s filler length extra ⦃ r s' => s'.memo = s.memo ∧ ∀ e, r = .Err e → e = .TooLarge ⦄ := by
  unfold string.room_for
  step with widen_spec h32 as ⟨cap, hcap⟩
  split
  · step as ⟨i, hi⟩
    split
    · simp [WP.spec_ok, WP.uncurry']
    · exact room_for_both h32 s filler length extra
  · exact room_for_both h32 s filler length extra

abbrev PostC {α : Type} (toks : alloc.vec.Vec token.Token) (s : Parser) (Q : α → Parser → Prop)
    (r : core.result.Result α error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧ (∀ e, r = .Err e → e = .TooLarge ∧ (viewOf s').Big) ∧ ∀ v, r = .Ok v → Q v s'

theorem room_break_c {α β : Type} (toks : alloc.vec.Vec token.Token) (s s1 : Parser) (Q : α → Parser → Prop)
    (r : core.result.Result β error.ParseError) (h1 : Good toks s1) (h2 : Grow s s1) (hm : s1.memo = s.memo)
    (htl : ∀ e, r = .Err e → e = .TooLarge)
    (h3 : ∀ e, r = .Err e → (viewOf s1).Big)
    (res : core.result.Result Never error.ParseError)
    (hcf : r = unbranch (core.ops.control_flow.ControlFlow.Break res)) :
    (do
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          α (core.convert.FromSame error.ParseError) res
      ok (r1, s1)) ⦃ r1 s' => PostC toks s Q r1 s' ⦄ := by
  cases res with
  | Ok x => exact nomatch x
  | Err e0 =>
    have e1 : r = .Err e0 := by simpa [unbranch] using hcf
    step as ⟨r3, hr3⟩
    simp only [resErr] at hr3
    simp only [hr3, PostC]
    exact ⟨h1, h2, hm, fun e he => ⟨htl e (by rw [e1]; cases he; rfl), h3 e (by rw [e1]; cases he; rfl)⟩, fun v hv => (by cases hv)⟩

theorem room_break_d {α β : Type} (toks : alloc.vec.Vec token.Token) (s s1 : Parser) (Q : α → Parser → Prop)
    (r : core.result.Result β error.ParseError) (h1 : Good toks s1) (h2 : Grow s s1) (hm : s1.memo = s.memo)
    (h3 : ∀ e, r = .Err e → e = .TooLarge ∧ (viewOf s1).Big)
    (res : core.result.Result Never error.ParseError)
    (hcf : r = unbranch (core.ops.control_flow.ControlFlow.Break res)) :
    (do
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          α (core.convert.FromSame error.ParseError) res
      ok (r1, s1)) ⦃ r1 s' => PostC toks s Q r1 s' ⦄ :=
  room_break_c toks s s1 Q r h1 h2 hm (fun e he => (h3 e he).1) (fun e he => (h3 e he).2) res hcf

abbrev NVPost (toks : alloc.vec.Vec token.Token) (s : Parser) (src : Slice U8) (raw : Bool)
    (vs : List Spec.Node) (n : Spec.Node) (r : core.result.Result (alloc.vec.Vec tree.NodeId) error.ParseError)
    (s' : Parser) : Prop :=
  PostC toks s (fun (v : alloc.vec.Vec tree.NodeId) (s' : Parser) => v.val.length ≤ U32.max ∧
    MeansAll (viewOf s') v.val (Spec.nodeValues (specSrc src) raw vs n)) r s'

theorem node_values_content (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (s : Parser) (values : alloc.vec.Vec tree.NodeId) (vs : List Spec.Node)
    (node : tree.NodeId) (n : Spec.Node) (raw : Bool) (hg : Good toks s) (hr : Room toks)
    (hv : values.val.length ≤ U32.max) (hvm : MeansAll (viewOf s) values.val vs)
    (hnm : Means (viewOf s) node n) :
    string.node_values source s values node raw ⦃ r s' => NVPost toks s source raw vs n r s' ⦄ := by
  unfold string.node_values
  step as ⟨sh, hsh⟩
  split
  · rename_i lit uni
    obtain ⟨lit0, rr, hnode, hlr, hlk⟩ := hsh
    obtain ⟨c, hc, hn⟩ := means_constant hnode hnm
    step with text_is_empty_eq source lit.range raw as ⟨b, hb⟩
    split
    · simp only [WP.spec_ok, WP.uncurry', NVPost, PostC]
      refine ⟨hg, Grow.refl _, trivial, fun _ h => (by cases h), fun v h => ?_⟩
      cases h
      refine ⟨hv, ?_⟩
      have : Spec.textIsEmpty (specSrc source) (specSpan rr) raw = true := by
        rw [← hlr]; rwa [← hb]
      simp [hn, Spec.nodeValues, this, hvm]
    · rename_i hne
      have hne' : Spec.textIsEmpty (specSrc source) (specSpan rr) raw = false := by
        rw [← hlr, ← hb]; simpa using hne
      step with WP.spec_and (room_for_spec h32 toks s node (alloc.vec.Vec.len values) 1#usize hg
        (by simp only [alloc.vec.Vec.len_val]; scalar_tac)) (room_for_memo h32 s node (alloc.vec.Vec.len values) 1#usize) as ⟨r, s1, h1, h2, h3, h4, hm, htl⟩
      step as ⟨cf, hcf⟩
      cases cf with
      | Continue u =>
        have hr' : r = .Ok () := by simp [hcf, unbranch]
        have h4' := h4 hr'
        simp only [alloc.vec.Vec.len_val] at h4'
        step with trimmed_literal_eq source lit raw as ⟨o, ho⟩
        cases o with
        | none =>
          simp only [] at ho
          step as ⟨w, hw⟩
          simp only [NVPost, PostC]
          refine ⟨h1, h2, hm, fun _ h => (by cases h), fun x hx => ?_⟩
          cases hx
          refine ⟨?_, ?_⟩
          · simp only [hw, List.length_append, List.length_singleton]
            scalar_tac
          · simp only [hw, hn, Spec.nodeValues, hne', Bool.false_eq_true, ↓reduceIte]
            rw [hlr] at ho
            rw [ho]
            exact MeansAll.append (hvm.grow h2.2) (MeansAll.single (by rw [← hn]; exact hnm.grow h2.2))
        | some t =>
          simp only [] at ho
          step with add_literal_exact toks s1 t none h1 hr as ⟨r1, s2, k1, k2, k3, k4⟩
          step as ⟨cf1, hcf1⟩
          cases cf1 with
          | Continue val =>
            have hr1 : r1 = .Ok val := by simp [hcf1, unbranch]
            rcases k4 with ⟨he, _⟩ | ⟨id, hid, hid2, hview⟩
            · rw [he] at hr1; cases hr1
            · rw [hid] at hr1
              cases hr1
              step as ⟨w, hw⟩
              simp only [NVPost, PostC]
              refine ⟨k1, Grow.trans h2 k2, k3.trans hm, fun _ h => (by cases h), fun x hx => ?_⟩
              cases hx
              refine ⟨?_, ?_⟩
              · simp only [hw, List.length_append, List.length_singleton]
                scalar_tac
              · have hk : constantOf t.kind = some c := by rw [ho.2, hlk]; exact hc
                have hm := str_constant_means (viewOf s1) val t none c hid2 hk
                rw [← hview] at hm
                have e1 : (specSpan t.range) = Spec.trimmedRange (specSrc source) (specSpan rr) raw := by
                  rw [ho.1, hlr]
                simp only [hw, hn, Spec.nodeValues, hne', Bool.false_eq_true, ↓reduceIte]
                rw [← e1]
                exact MeansAll.append ((hvm.grow h2.2).grow k2.2) (MeansAll.single hm)
          | Break res =>
            cases res with
            | Ok x => exact nomatch x
            | Err e0 =>
              have e1 : r1 = .Err e0 := by simpa [unbranch] using hcf1
              rcases k4 with ⟨he, hbig⟩ | ⟨id, hid, _⟩
              · step as ⟨r3, hr3⟩
                simp only [resErr] at hr3
                simp only [hr3, NVPost, PostC]
                exact ⟨k1, Grow.trans h2 k2, k3.trans hm, fun e he' => ⟨by cases he'; rw [he] at e1; cases e1; rfl, hbig⟩, fun v hv' => (by cases hv')⟩
              · rw [hid] at e1; cases e1
      | Break res => exact room_break_c toks s s1 _ r h1 h2 hm htl h3 res hcf
  · rename_i l
    obtain ⟨rr, hnode⟩ := hsh
    obtain ⟨vs', hn, hmall⟩ := means_joined hnode hnm
    step with list_items_spec h32 s l as ⟨more, hn1⟩
    have hnl : more.val.length ≤ U32.max := by
      rw [hn1]
      simp only [List.length_take]
      scalar_tac
    step with WP.spec_and (room_for_spec h32 toks s node (alloc.vec.Vec.len values) (alloc.vec.Vec.len more) hg
      (by simp only [alloc.vec.Vec.len_val]; scalar_tac)) (room_for_memo h32 s node (alloc.vec.Vec.len values) (alloc.vec.Vec.len more)) as ⟨r, s1, h1, h2, h3, h4, hm, htl⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue u =>
      have hr' : r = .Ok () := by simp [hcf, unbranch]
      have h4' := h4 hr'
      simp only [alloc.vec.Vec.len_val] at h4'
      have hcap : values.val.length + (alloc.vec.Vec.deref more).length ≤ Usize.max := by
        simp only [vec_deref_length]
        scalar_tac
      step with seq_extend_content values (alloc.vec.Vec.deref more) hcap as ⟨w, hw⟩
      simp only [NVPost, PostC]
      refine ⟨h1, h2, hm, fun _ h => (by cases h), fun x hx => ?_⟩
      cases hx
      refine ⟨?_, ?_⟩
      · have hdl := vec_deref_length more
        have hdv : (alloc.vec.Vec.deref more).val = more.val := by simp [alloc.vec.Vec.deref]
        rw [hw, hdv, List.length_append]
        scalar_tac
      · simp only [hw, hn, Spec.nodeValues]
        have hm2 : MeansAll (viewOf s) (alloc.vec.Vec.deref more).val vs' := by
          have hdv : (alloc.vec.Vec.deref more).val = more.val := by simp [alloc.vec.Vec.deref]
          rw [hdv, hn1]; exact hmall
        exact MeansAll.append (hvm.grow h2.2) (hm2.grow h2.2)
    | Break res => exact room_break_c toks s s1 _ r h1 h2 hm htl h3 res hcf
  · rename_i hother
    obtain ⟨ho1, ho2⟩ := means_other hsh hnm
    step with WP.spec_and (room_for_spec h32 toks s node (alloc.vec.Vec.len values) 1#usize hg
      (by simp only [alloc.vec.Vec.len_val]; scalar_tac)) (room_for_memo h32 s node (alloc.vec.Vec.len values) 1#usize) as ⟨r, s1, h1, h2, h3, h4, hm, htl⟩
    step as ⟨cf, hcf⟩
    cases cf with
    | Continue u =>
      have hr' : r = .Ok () := by simp [hcf, unbranch]
      have h4' := h4 hr'
      simp only [alloc.vec.Vec.len_val] at h4'
      step as ⟨w, hw⟩
      simp only [NVPost, PostC]
      refine ⟨h1, h2, hm, fun _ h => (by cases h), fun x hx => ?_⟩
      cases hx
      refine ⟨?_, ?_⟩
      · simp only [hw, List.length_append, List.length_singleton]
        scalar_tac
      · rw [node_values_other _ _ _ _ ho1 ho2, hw]
        exact MeansAll.append (hvm.grow h2.2) (MeansAll.single (hnm.grow h2.2))
    | Break res => exact room_break_c toks s s1 _ r h1 h2 hm htl h3 res hcf


theorem MeansAll.uncons {l : View} {a : tree.NodeId} {ids : List tree.NodeId} {vs : List Spec.Node}
    (h : MeansAll l (a :: ids) vs) :
    ∃ v vs', vs = v :: vs' ∧ Means l a v ∧ MeansAll l ids vs' := by
  obtain ⟨K, hK⟩ := h
  have key : ∀ K', K ≤ K' → ∃ b bs, meaning l K' a = some b ∧ ids.mapM (meaning l K') = some bs ∧
      b :: bs = vs := by
    intro K' hK'
    have h1 := hK K' hK'
    cases hb : meaning l K' a with
    | none => simp [List.mapM_cons, hb] at h1
    | some b =>
      cases hq : ids.mapM (meaning l K') with
      | none => simp [List.mapM_cons, hb, hq] at h1
      | some bs =>
        refine ⟨b, bs, rfl, rfl, ?_⟩
        simp [List.mapM_cons, hb, hq] at h1
        exact h1
  obtain ⟨b0, bs0, hb0, _, hv0⟩ := key K (Nat.le_refl _)
  subst hv0
  refine ⟨b0, bs0, rfl, ⟨K, hb0⟩, K, fun K' hK' => ?_⟩
  obtain ⟨b, bs, _, hbs, hq⟩ := key K' hK'
  have := List.cons.inj hq
  rw [← this.2]
  exact hbs

theorem joined_values_loop_content (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (nodes : Slice tree.NodeId) (raw : Bool) :
    ∀ (n : Nat) (s : Parser) (values : alloc.vec.Vec tree.NodeId) (vs ns : List Spec.Node)
      (index : Usize), nodes.length - index.val < n → index.val ≤ nodes.length →
      Good toks s → Room toks → values.val.length ≤ U32.max →
      MeansAll (viewOf s) values.val vs → MeansAll (viewOf s) (nodes.val.drop index.val) ns →
      string.joined_values_loop source s nodes raw values index ⦃ r s' =>
        PostC toks s (fun (v : alloc.vec.Vec tree.NodeId) (s' : Parser) => v.val.length ≤ U32.max ∧
          MeansAll (viewOf s') v.val (ns.foldl (Spec.nodeValues (specSrc source) raw) vs)) r s' ⦄ := by
  intro n
  induction n with
  | zero => intro s values vs ns index hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro s values vs ns index hn hi hg hr hv hvm hnm
    unfold string.joined_values_loop
    dsimp only
    have hl := Slice.len_val nodes
    split
    · rename_i hlt
      have hlt' : index.val < nodes.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hlt'] at hnm
      obtain ⟨v1, ns', hns, hm1, hm2⟩ := hnm.uncons
      step as ⟨ni, hni⟩
      have hmn : Means (viewOf s) ni v1 := by rw [hni]; exact hm1
      step with node_values_content h32 toks source s values vs ni v1 raw hg hr hv hvm hmn as ⟨r, s1, h1, h2, hm, h3, h4⟩
      step as ⟨cf, hcf⟩
      cases cf with
      | Continue v =>
        have hr' : r = .Ok v := by simp [hcf, unbranch]
        obtain ⟨h4a, h4b⟩ := h4 v hr'
        step as ⟨i1, hi1⟩
        have hm2' : MeansAll (viewOf s1) (nodes.val.drop i1.val) ns' := by
          rw [hi1]
          exact hm2.grow h2.2
        step with ih s1 v _ ns' i1 (by scalar_tac) (by scalar_tac) h1 hr h4a h4b hm2' as ⟨r2, s2, k1, k2, km, k3, k4⟩
        refine ⟨k1, Grow.trans h2 k2, km.trans hm, k3, fun x hx => ?_⟩
        obtain ⟨k4a, k4b⟩ := k4 x hx
        refine ⟨k4a, ?_⟩
        rw [hns]
        exact k4b
      | Break res => exact room_break_d toks s s1 _ r h1 h2 hm h3 res hcf
    · rename_i hge
      have hnil : nodes.val.drop index.val = [] := List.drop_of_length_le (by scalar_tac)
      rw [hnil] at hnm
      obtain ⟨K, hK⟩ := hnm
      have hns : ns = [] := by
        have := hK K (Nat.le_refl _)
        simpa using this.symm
      subst hns
      simp only [WP.spec_ok, WP.uncurry', PostC]
      exact ⟨hg, Grow.refl _, trivial, fun _ h => (by cases h), fun v h => by cases h; exact ⟨hv, hvm⟩⟩

theorem joined_values_content (h32 : U32.max < Usize.max) (toks : alloc.vec.Vec token.Token)
    (source : Slice U8) (s : Parser) (nodes : Slice tree.NodeId) (raw : Bool) (ns : List Spec.Node)
    (hg : Good toks s) (hr : Room toks) (hnm : MeansAll (viewOf s) nodes.val ns) :
    string.joined_values source s nodes raw ⦃ r s' =>
      PostC toks s (fun (v : alloc.vec.Vec tree.NodeId) (s' : Parser) => v.val.length ≤ U32.max ∧
        MeansAll (viewOf s') v.val (Spec.joinedValues (specSrc source) raw ns)) r s' ⦄ := by
  unfold string.joined_values
  exact joined_values_loop_content h32 toks source nodes raw (nodes.length + 1) s
    (alloc.vec.Vec.new tree.NodeId) [] ns 0#usize (by scalar_tac) (by scalar_tac) hg hr (by simp)
    (MeansAll.nil _) (by simpa using hnm)

end seedbed_python.parser
