import Proofs.Parser.ImportDottedAsNames
import Proofs.Parser.ListCallee
import Proofs.Parser.DelTargetsSolid
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem dotted_as_names_solid_body (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos y : Usize)
    (hfit : SeedsFit .dotted_as_name seeds pos.val) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hS : RuleSpec st toks src .dotted_as_name import.parse_dotted_as_name y)
    (s : Parser) (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    dotted_as_namesBody src s pos y ⦃ r _ => SolidEndL toks r ⦄ := by
  unfold dotted_as_namesBody
  step with hS seeds s pos he hfit hg hp hml hm hms as ⟨r1, s1, h1⟩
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
      subst_vars
      simp only [SolidEndL]
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step*
      subst_vars
      simp only [SolidEndL]
    | some first =>
      simp only []
      obtain ⟨av, hsa, hmv⟩ := g6
      obtain ⟨g31, g32, g33⟩ := g3
      step with first_item_content as ⟨q0, hq0, hq0i⟩
      obtain ⟨items0, e0⟩ := q0
      simp only [] at hq0 hq0i
      subst hq0
      step with gather_step st toks src seeds hr .CommaDottedAsName (tokThen .Comma import.parse_dotted_as_name)
        .Comma .dotted_as_name y (y.val / 2) first.«end»
        (fun src s pos x => by unfold parser.separated_item tokThen; simp [parser.separator])
        (fun e he' => tok_then_alt st toks src seeds .Comma .dotted_as_name import.parse_dotted_as_name e y
          (y.val / 2)
          (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) (by simp) he (Nat.le_refl _)
          (SeedsFit.later hfit (by scalar_tac)) hS) s1 first (.val (.node av)) items0 hq0i (Nat.le_refl _)
        g32 g4 g1 (by rw [g2.1]; exact hml) g5 g7 as ⟨r2, s2, b1, b2, b3⟩
      step as ⟨cf1, hcf1⟩
      cases cf1 with
      | Break residual =>
        cases residual with
        | Ok y => exact nomatch y
        | Err e =>
          simp only [unbranch] at hcf1
          subst hcf1
          step*
          subst_vars
          simp only [SolidEndL]
      | Continue val1 =>
        simp only [unbranch] at hcf1
        subst hcf1
        obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c9, c7, c8⟩ := b3
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (some _)›
        exact c3

def DottedSolid (toks : alloc.vec.Vec token.Token) (src : Slice U8) (st : Spec.Stubs) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit .dotted_as_names seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    import.parse_dotted_as_names src s pos b ⦃ r _ => SolidEndL toks r ⦄

theorem dotted_as_names_solid_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val →
      RuleSpec st toks src .dotted_as_name import.parse_dotted_as_name c) :
    DottedSolid toks src st b := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [parse_dotted_as_names_eq]
  by_cases hb : b.val = 0
  · refine WP.spec_mono (viaDescendL_zero dotted_as_namesBody src s pos b hb) ?_
    rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩
    exact trivial
  · refine viaDescendL_pos dotted_as_namesBody src s pos b (by scalar_tac) (fun y hy => ?_)
    exact dotted_as_names_solid_body st toks src seeds hr pos y (SeedsFit.lower hfit (by decide)) he hp
      (hS y hy) s hg hml hm hms

theorem import_means (l : View) (id : tree.NodeId) (nl : tree.NodeList) (range : text.TextRange)
    (ids : List tree.NodeId) (vs : List Spec.Node) (k : Nat) (hid : id.val = l.nodes.length)
    (hs : slice l.lists nl.start.val nl.len.val = some ids) (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Stmt (.Import nl), range⟩) id (.importStmt vs (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Stmt (.Import nl), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some vs :=
    listMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Stmt (.Import nl), range⟩) k a) ids vs hm
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm']
  rfl

def importNameAlt : Spec.Peg Spec.Rule := .seq [.tok .KwImport, .ref .dotted_as_names]

def importNameTail (state1 : Parser) (body : alloc.vec.Vec tree.NodeId) (pos after : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let s := alloc.vec.Vec.deref body
  let (r2, state2) ← action.add_list state1 s
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    action.finish state2 (tree.NodeKind.Stmt (tree.Stmt.Import val2)) pos after
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state2)

def importNameBody : RuleFn := fun source state pos val => do
  let b ← parser.«at» state pos token.TokenKind.KwImport
  if b
  then
    let i ← pos + 1#usize
    let (r1, state1) ← import.parse_dotted_as_names source state i val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | none => do
        let r2 ← no_match tree.NodeId
        ok (r2, state1)
      | some names => importNameTail state1 names.value pos names.«end»
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state1)
  else do
    let r1 ← no_match tree.NodeId
    ok (r1, state)

theorem parse_import_name_eq : import.parse_import_name = viaDescend importNameBody := by
  funext src s pos x
  unfold import.parse_import_name viaDescend importNameBody importNameTail
  rfl

theorem import_name_body (st : Spec.Stubs) : (Spec.grammar st).body .import_name =
    .choice ([] ++ [importNameAlt]) := rfl

theorem import_name_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .import_name = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem import_name_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q a : Nat) (ns : List Spec.Node) :
    (Spec.grammar st).action src toks .import_name p q (.alt 0 (.seq [.tok a, .val (.nodes ns)])) =
      .node (.importStmt ns (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.importNameAction]

theorem import_tail_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (s s1 : Parser) (body : alloc.vec.Vec tree.NodeId) (pos after : Usize)
    (vs : List Spec.Node) (f : Nat) (g1 : Good toks s1) (g2 : Grow s s1)
    (hmem : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val)
    (hms : MemoSolid toks s1.memo.val)
    (hp : pos.val < toks.val.length) (hlt : pos.val < after.val) (hle : after.val ≤ toks.val.length)
    (hs0 : 0 < after.val) (hs1 : after.val - 1 < toks.val.length)
    (hs2 : Spec.isLayoutKind (toks.val[after.val - 1]).kind = false)
    (hmv : MeansAll (viewOf s1) body.val vs)
    (hev : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n importNameAlt)
      (.ok (.seq [.tok pos.val, .val (.nodes vs)]) after.val)) :
    importNameTail s1 body pos after ⦃ r s2 => AltPost st toks src seeds pos
      (fun n => cx st (specSrc src) (specToks toks) pos.val n importNameAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .import_name pos.val nodes (.alt 0 t) hit)
      s r s2 ⦄ := by
  unfold importNameTail
  step with add_list_content toks s1 (alloc.vec.Vec.deref body) g1 hr as ⟨r2, s2, a1, a2, a3, a4, a5⟩
  step as ⟨cf2, hcf2⟩
  cases cf2 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf2
      subst hcf2
      step*
      obtain ⟨he, hbig⟩ := a4 e rfl
      subst he
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨a1, g2.trans a2, trivial, trivial, trivial, hbig⟩
  | Continue val2 =>
    simp only [unbranch] at hcf2
    subst hcf2
    simp only []
    obtain ⟨e2, st2, ln2⟩ := a5 val2 rfl
    step with finish_range toks s2 (.Stmt (.Import val2)) pos after a1 hr hlt hle
      as ⟨r4, s4, f1, f2, f3, f4⟩
    rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl, hel, hn⟩
    · exact ⟨f1, g2.trans (a2.trans f2), trivial, trivial, trivial, hlen⟩
    · refine ⟨f1, g2.trans (a2.trans f2), ⟨by scalar_tac, hle, by rw [viewOf_nodes hn]; simp [hid]⟩,
        ⟨hs0, hs1, hs2⟩, ⟨by rw [f3, a3]; exact MemoCorrect.grow hmem (a2.2.trans f2.2),
          by rw [f3, a3]; exact hms⟩,
        .seq [.tok pos.val, .val (.nodes vs)], hev,
        ⟨.importStmt vs (Spec.extra (specToks toks) pos.val after.val), import_name_actions st _ _ _ _ _, ?_⟩⟩
      rw [extra_range toks pos.val after.val hp hs1 hs0 hs2, hn]
      have hgrow : (viewOf s1).Sub (viewOf s2) := a2.2
      obtain ⟨K, hK⟩ := hmv.grow hgrow
      refine import_means (viewOf s2) id val2 _ body.val vs K (by simpa [viewOf, treeView] using hid) ?_
        (hK K (Nat.le_refl _))
      rw [e2]
      simp only [st2, ln2, vec_deref_length]
      have := slice_append (viewOf s1).lists body.val
      simpa [e2, st2, ln2, alloc.vec.Vec.deref] using this

theorem import_name_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2) (hfit : SeedsFit .import_name seeds pos.val)
    (he : EndsEof toks) (hp : pos.val < toks.val.length) (hr : Room toks)
    (hL : ListSpec st toks src .dotted_as_names import.parse_dotted_as_names x)
    (hD : DottedSolid toks src st x) :
    AltSpec st toks src seeds pos importNameBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n importNameAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .import_name pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold importNameBody
  step with at_kind_spec s pos .KwImport (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .KwImport ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk (by simp)
    step as ⟨i, hi⟩
    have hF : (fun n => cx st (specSrc src) (specToks toks) pos.val n importNameAlt) = fun n =>
        (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] (pos.val + 1)
          .dotted_as_names).bind
          (kont st (specSrc src) (specToks toks) n [] [.tok pos.val]) := by
      funext n
      show SQ st _ _ n _ [] pos.val = _
      rw [SQ_tok]
      simp only [hk', ↓reduceIte]
      rw [SQ_ref]
      rfl
    rw [hF]
    step with WP.spec_and
      (hL seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext) hml hm hms)
      (hD seeds s i he (SeedsFit.later hfit (by rw [hi]; scalar_tac)) hg (by rw [hi]; exact hnext) hml hm hms)
      as ⟨r1, s1, h1, hsol⟩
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
        exact ⟨g1, g2, trivial, trivial, trivial,
          lc_err st toks src _ _ _ _ hf _ _ _ _ g6⟩
    | Continue val1 =>
      simp only [unbranch] at hcf1
      subst hcf1
      cases val1 with
      | none =>
        simp only []
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨g1, g2, trivial, trivial, ⟨g5, g7⟩, lc_none st toks src _ _ _ _ g6⟩
      | some inner =>
        simp only []
        obtain ⟨vs, hsa, hmv⟩ := g6
        obtain ⟨h31, h32, h33⟩ := g3
        obtain ⟨hs0, hs1, hs2⟩ := hsol
        have hev : Eventually (fun n => cx st (specSrc src) (specToks toks) pos.val n importNameAlt)
            (.ok (.seq [.tok pos.val, .val (.nodes vs)]) inner.«end».val) := by
          rw [hF]
          exact lc_yes st toks src _ _ _ vs _ _ _ hsa (fun n => by simp [SQ_nil])
        step with import_tail_alt st toks src seeds hr s s1 inner.value pos inner.«end» vs f g1 g2
          g5 g7 hp (by scalar_tac) h32 hs0 hs1 hs2 hmv hev as ⟨r2, s2, f1⟩
        rw [hF] at f1
        exact f1
  · rename_i hb
    have hk' := kindAt_of_not_at toks s pos.val .KwImport ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [cx, importNameAlt, Spec.exec, Spec.execSeq, hk'])⟩

theorem import_name_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) (hL : ListSpec st toks src .dotted_as_names import.parse_dotted_as_names x)
    (hD : DottedSolid toks src st x) :
    RawSpec st toks src .import_name importNameBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .import_name _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _
      (import_name_alt st toks src seeds pos x _ (by scalar_tac) hfit he hp hr hL hD))
  rw [chain_run st _ _ .import_name pos.val [] importNameAlt (import_name_not_leftRec st)
    (import_name_body st) n]
  rfl

theorem parse_import_name_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hL : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .dotted_as_names import.parse_dotted_as_names c)
    (hD : ∀ c, c.val + 1 = b.val → DottedSolid toks src st c) :
    RuleSpec st toks src .import_name import.parse_import_name b := by
  rw [parse_import_name_eq]
  exact desc_rule_step st toks src .import_name importNameBody b
    (fun c hc => import_name_raw_step st toks src hr c (hL c hc) (hD c hc))

end seedbed_python.parser
