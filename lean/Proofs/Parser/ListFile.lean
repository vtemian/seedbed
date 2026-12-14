import Proofs.Parser.ListStatement
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def fileAlt : Spec.Peg Spec.Rule := .seq [.opt (.ref .statements), .tok .EndOfFile]

def optRefK (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (n : Nat)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => SQ st src toks n rest (acc ++ [.opt (some t)]) q
  | .fail => SQ st src toks n rest (acc ++ [.opt none]) p
  | .cutFail => SQ st src toks n rest (acc ++ [.opt none]) p
  | .error => some .error

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem sq_opt_ref_file (n : Nat) (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) :
    SQ st src toks n (.opt (.ref N) :: rest) acc p =
      (Spec.run (Spec.grammar st) src toks n [] p N).bind (optRefK st src toks n rest acc p) := by
  simp only [SQ, Spec.execSeq, Spec.exec, Spec.seedFor]
  cases hx : Spec.run (Spec.grammar st) src toks n [] p N with
  | none => rfl
  | some res => cases res <;> simp [optRefK, Spec.optRes, SQ, Spec.Peg.isCut]

theorem opt_ref_ok (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p q : Nat) (t : Spec.PTree Spec.Value) {x : Spec.Res Spec.Value}
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] p N) (.ok t q))
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [.opt (some t)]) q) x) :
    Eventually (fun n => SQ st src toks n (.opt (.ref N) :: rest) acc p) x := by
  simp only [sq_opt_ref_file]
  exact eventually_bind (G := fun n r => optRefK st src toks n rest acc p r) hev h

theorem opt_ref_fail (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat) {x : Spec.Res Spec.Value}
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] p N) .fail)
    (h : Eventually (fun n => SQ st src toks n rest (acc ++ [.opt none]) p) x) :
    Eventually (fun n => SQ st src toks n (.opt (.ref N) :: rest) acc p) x := by
  simp only [sq_opt_ref_file]
  exact eventually_bind (G := fun n r => optRefK st src toks n rest acc p r) hev h

theorem opt_ref_error (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p : Nat)
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) src toks n [] p N) .error) :
    Eventually (fun n => SQ st src toks n (.opt (.ref N) :: rest) acc p) .error := by
  simp only [sq_opt_ref_file]
  exact eventually_bind (G := fun n r => optRefK st src toks n rest acc p r) hev
    (eventually_const (fun _ => rfl))

theorem opt_ref_none (N : Spec.Rule) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (p f : Nat)
    (h : Spec.run (Spec.grammar st) src toks f [] p N = none) :
    SQ st src toks f (.opt (.ref N) :: rest) acc p = none := by
  rw [sq_opt_ref_file, h]
  rfl

theorem sq_eof_yes (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat)
    (hk : Spec.kindAt toks q = some .EndOfFile) :
    SQ st src toks n [.tok .EndOfFile] acc q = some (.ok (.seq (acc ++ [.tok q])) (q + 1)) := by
  rw [SQ_tok]
  simp [hk, SQ_nil]

theorem sq_eof_no (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat)
    (hk : Spec.kindAt toks q ≠ some .EndOfFile) :
    SQ st src toks n [.tok .EndOfFile] acc q = some .fail := by
  rw [SQ_tok]
  simp [hk]

end


def fileTail (state1 : Parser) (body : alloc.vec.Vec tree.NodeId) (pos after : Usize) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let s := alloc.vec.Vec.deref body
  let (r2, state2) ← action.add_list state1 s
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    let s1 := alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId)
    let (r3, state3) ← action.add_list state2 s1
    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf3 with
    | core.ops.control_flow.ControlFlow.Continue val3 =>
      let i ← after + 1#usize
      action.finish state3 (tree.NodeKind.Mod (tree.Mod.Module val2 val3)) pos i
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r4, state3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r3, state2)

def fileBody : RuleFn := fun source state pos val => do
  let (r1, state1) ← statement.parse_statements source state pos val
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    let (body, after) ←
      match val1 with
      | none => ok (alloc.vec.Vec.new tree.NodeId, pos)
      | some hit => ok (hit.value, hit.«end»)
    let b ← parser.«at» state1 after token.TokenKind.EndOfFile
    if b
    then fileTail state1 body pos after
    else do
      let r2 ← no_match tree.NodeId
      ok (r2, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r2, state1)

theorem parse_file_eq : statement.parse_file = viaDescend fileBody := by
  funext src s pos x
  unfold statement.parse_file viaDescend fileBody fileTail
  rfl

theorem module_means (l : View) (id : tree.NodeId) (nl1 nl2 : tree.NodeList) (range : text.TextRange)
    (ids : List tree.NodeId) (vs : List Spec.Node) (k : Nat) (hid : id.val = l.nodes.length)
    (hs : slice l.lists nl1.start.val nl1.len.val = some ids) (hm : ids.mapM (meaning l k) = some vs) :
    Means (l.push ⟨.Mod (.Module nl1 nl2), range⟩) id (.module vs) := by
  refine ⟨k + 1, ?_⟩
  have hm' : ids.mapM (meaning ⟨l.nodes ++ [⟨.Mod (.Module nl1 nl2), range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some vs :=
    listMapM_le (fun a => meaning_le (View.Sub.push l ⟨.Mod (.Module nl1 nl2), range⟩) k a) ids vs hm
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, hs, Option.bind_some, hm']
  rfl


theorem file_tail_spec (toks : alloc.vec.Vec token.Token) (hr : Room toks) (s1 : Parser)
    (body : alloc.vec.Vec tree.NodeId) (pos after : Usize) (hg : Good toks s1)
    (hle : pos.val ≤ after.val) (hlt : after.val < toks.val.length) (vs : List Spec.Node)
    (hmv : MeansAll (viewOf s1) body.val vs) :
    fileTail s1 body pos after ⦃ r s' => Good toks s' ∧ Grow s1 s' ∧ s'.memo = s1.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id i, r = .Ok (some ⟨id, i⟩) ∧ i.val = after.val + 1 ∧
        id.val < s'.arena.nodes.val.length ∧ Means (viewOf s') id (.module vs)) ⦄ := by
  unfold fileTail
  step with add_list_content toks s1 (alloc.vec.Vec.deref body) hg hr as ⟨r2, s2, g1, g2, g3, g4, g5⟩
  step as ⟨cf2, hcf2⟩
  cases cf2 with
  | Break residual =>
    cases residual with
    | Ok y => exact nomatch y
    | Err e =>
      simp only [unbranch] at hcf2
      subst hcf2
      step*
      obtain ⟨he, hbig⟩ := g4 e rfl
      subst he
      obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
      exact ⟨g1, g2, g3, Or.inl ⟨by simp [resErr], hbig⟩⟩
  | Continue val2 =>
    simp only [unbranch] at hcf2
    subst hcf2
    simp only []
    step with add_list_content toks s2 (alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId)) g1 hr as
      ⟨r3, s3, h1, h2, h3, h4, h5⟩
    step as ⟨cf3, hcf3⟩
    cases cf3 with
    | Break residual =>
      cases residual with
      | Ok y => exact nomatch y
      | Err e =>
        simp only [unbranch] at hcf3
        subst hcf3
        step*
        obtain ⟨he, hbig⟩ := h4 e rfl
        subst he
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨h1, g2.trans h2, by rw [h3, g3], Or.inl ⟨by simp [resErr], hbig⟩⟩
    | Continue val3 =>
      simp only [unbranch] at hcf3
      subst hcf3
      simp only []
      obtain ⟨e2, st2, ln2⟩ := g5 val2 rfl
      obtain ⟨e3, st3, ln3⟩ := h5 val3 rfl
      step as ⟨i, hi⟩
      step with finish_range toks s3 (.Mod (.Module val2 val3)) pos i h1 hr (by scalar_tac) (by scalar_tac)
        as ⟨r4, s4, f1, f2, f3, f4⟩
      have hgrow : (viewOf s1).Sub (viewOf s3) := by
        rw [e3, e2]
        exact ⟨List.prefix_refl _, by simp, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
      rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hh1, hh2, hv⟩
      · exact ⟨f1, g2.trans (h2.trans f2), by rw [f3, h3, g3], Or.inl ⟨rfl, hlen⟩⟩
      · refine ⟨f1, g2.trans (h2.trans f2), by rw [f3, h3, g3], Or.inr ⟨id, i, rfl, by scalar_tac, ?_, ?_⟩⟩
        · rw [viewOf_nodes hv]
          simp [hid]
        · rw [hv]
          obtain ⟨K, hK⟩ := hmv.grow hgrow
          refine module_means (viewOf s3) id val2 val3 _ body.val vs K (by simpa [viewOf, treeView] using hid)
            ?_ (hK K (Nat.le_refl _))
          rw [e3, e2]
          simp only [st2, ln2, vec_deref_length]
          have := slice_append (viewOf s1).lists body.val
          simpa [e3, e2, st2, ln2, alloc.vec.Vec.deref, alloc.vec.Vec.new] using this


theorem file_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q : Nat) :
    (∀ ns j, (Spec.grammar st).action src toks .file p q (.alt 0 (.seq [.opt (some (.val (.nodes ns))), .tok j])) =
      .node (.module ns)) := by
  intro ns j
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.fileAction]

theorem file_body (st : Spec.Stubs) : (Spec.grammar st).body .file = .choice ([] ++ [fileAlt]) := rfl

theorem file_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .file = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem file_agrees_of (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos x : Usize)
    (nodes : View) (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError)
    (h : Agree (fun n => cx st (specSrc src) (specToks toks) pos.val n fileAlt) ((x.val + 1) / 2 - 1)
      (fun t hit => ActQ st (specSrc src) (specToks toks) .file pos.val nodes (.alt 0 t) hit) nodes.Big r) :
    Agrees st (specSrc src) (specToks toks) .file pos.val ((x.val + 1) / 2) nodes r := by
  refine agrees_of_chain st _ _ .file pos.val
    (fun n => (cx st (specSrc src) (specToks toks) pos.val n fileAlt).bind (chooseNext 0 (some .fail)))
    (fun n => ?_) nodes _ _ (by scalar_tac) r (agree_last h)
  rw [chain_run st _ _ .file pos.val [] fileAlt (file_not_leftRec st) (file_body st) n]
  rfl

theorem file_ag_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos : Usize)
    (f f' : Nat) (hf : f ≤ f') (nodes : View) (e : error.ParseError)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (a6 : AgreesL st (specSrc src) (specToks toks) .statements pos.val f' nodes (.Err e)) :
    Agree (fun n => cx st (specSrc src) (specToks toks) pos.val n fileAlt) f Q nodes.Big (.Err e) := by
  cases e with
  | InvalidSyntax o => exact opt_ref_error st _ _ .statements [.tok .EndOfFile] [] pos.val (ev_run a6)
  | TooDeep o =>
    exact opt_ref_none st _ _ .statements [.tok .EndOfFile] [] pos.val f
      (run_none_of_parseRule (parseRule_none_le st _ _ hf a6))
  | TooLarge => exact a6

theorem file_ag_yes (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos : Usize)
    (f : Nat) (nodes : View) (after : Nat) (vs : List Spec.Node) (id : tree.NodeId) (i : Usize)
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .statements)
      (.ok (.val (.nodes vs)) after))
    (hk : Spec.kindAt (specToks toks) after = some .EndOfFile) (hi : i.val = after + 1)
    (hmean : Means nodes id (.module vs)) :
    Agree (fun n => cx st (specSrc src) (specToks toks) pos.val n fileAlt) f
      (fun t hit => ActQ st (specSrc src) (specToks toks) .file pos.val nodes (.alt 0 t) hit) nodes.Big
      (.Ok (some ⟨id, i⟩)) := by
  refine ⟨.seq [.opt (some (.val (.nodes vs))), .tok after], ?_, ⟨.module vs, ?_, hmean⟩⟩
  · rw [hi]
    exact opt_ref_ok st _ _ .statements [.tok .EndOfFile] [] pos.val after _ hev
      (eventually_const (fun n => sq_eof_yes st _ _ n _ after hk))
  · exact file_actions st _ _ _ vs after

theorem file_ag_yes_none (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos : Usize)
    (f : Nat) (nodes : View) (id : tree.NodeId) (i : Usize)
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .statements)
      .fail)
    (hk : Spec.kindAt (specToks toks) pos.val = some .EndOfFile) (hi : i.val = pos.val + 1)
    (hmean : Means nodes id (.module [])) :
    Agree (fun n => cx st (specSrc src) (specToks toks) pos.val n fileAlt) f
      (fun t hit => ActQ st (specSrc src) (specToks toks) .file pos.val nodes (.alt 0 t) hit) nodes.Big
      (.Ok (some ⟨id, i⟩)) := by
  refine ⟨.seq [.opt none, .tok pos.val], ?_, ⟨.module [], ?_, hmean⟩⟩
  · rw [hi]
    exact opt_ref_fail st _ _ .statements [.tok .EndOfFile] [] pos.val hev
      (eventually_const (fun n => sq_eof_yes st _ _ n _ pos.val hk))
  · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.fileAction]

theorem file_ag_no_some (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos : Usize)
    (f : Nat) (nodes : View) (after : Nat) (vs : List Spec.Node)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .statements)
      (.ok (.val (.nodes vs)) after))
    (hk : Spec.kindAt (specToks toks) after ≠ some .EndOfFile) :
    Agree (fun n => cx st (specSrc src) (specToks toks) pos.val n fileAlt) f Q nodes.Big (.Ok none) :=
  opt_ref_ok st _ _ .statements [.tok .EndOfFile] [] pos.val after _ hev
    (eventually_const (fun n => sq_eof_no st _ _ n _ after hk))

theorem file_ag_no_none (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (pos : Usize)
    (f : Nat) (nodes : View)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (hev : Eventually (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] pos.val .statements)
      .fail)
    (hk : Spec.kindAt (specToks toks) pos.val ≠ some .EndOfFile) :
    Agree (fun n => cx st (specSrc src) (specToks toks) pos.val n fileAlt) f Q nodes.Big (.Ok none) :=
  opt_ref_fail st _ _ .statements [.tok .EndOfFile] [] pos.val hev
    (eventually_const (fun n => sq_eof_no st _ _ n _ pos.val hk))

theorem tok_kind_eq {a b : alloc.vec.Vec token.Token} (h : a = b) {n : Nat} (h1 : n < a.val.length)
    (h2 : n < b.val.length) : (a.val[n]).kind = (b.val[n]).kind := by
  subst h
  rfl

def RawFile (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (g : RuleFn) (x : Usize) :
    Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit .file seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    g src s pos x ⦃ r s' => FilePost st toks src seeds pos ((x.val + 1) / 2) s r s' ⦄

theorem file_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hS : ListSpec st toks src .statements statement.parse_statements x) :
    RawFile st toks src fileBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  unfold fileBody
  step with hS seeds s pos he (SeedsFit.lower hfit (by decide)) hg hp hml hm hms as ⟨r1, s1, h1⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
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
      exact ⟨a1, a2, trivial, trivial, trivial,
        file_agrees_of st toks src pos x _ _ (file_ag_err st toks src pos _ _ (by scalar_tac) _ _ a6), trivial⟩
  | Continue val =>
    simp only [unbranch] at hcf
    subst hcf
    cases val with
    | none =>
      simp only []
      step with at_kind_spec s1 pos .EndOfFile
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
      have ht := a1.1
      have hev := ev_run a6
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        have hk' := kindAt_of_at toks s1 pos.val .EndOfFile ht hlt hkk
        have hlt' : pos.val < toks.val.length := by rw [← ht]; exact hlt
        step with file_tail_spec toks hr s1 (alloc.vec.Vec.new tree.NodeId) pos pos a1 (Nat.le_refl _) hlt' []
          (MeansAll.nil _) as ⟨r2, s2, f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hbig⟩ | ⟨id, i, rfl, hi, hid, hmean⟩
        · exact ⟨f1, a2.trans f2, trivial, trivial, trivial,
            file_agrees_of st toks src pos x _ _ hbig, trivial⟩
        · refine ⟨f1, a2.trans f2, ⟨by scalar_tac, by scalar_tac, hid⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
            by rw [f3]; exact MemoCorrect.grow a5 f2.2,
            file_agrees_of st toks src pos x _ _ (file_ag_yes_none st toks src pos _ _ id i hev hk' hi hmean),
            by rw [f3]; exact a7⟩
          have hp1 : i.val - 1 = pos.val := by scalar_tac
          simp only [hp1]
          exact (tok_kind_eq ht _ hlt').symm.trans hkk
      · rename_i hb
        step*
        have hk' : Spec.kindAt (specToks toks) pos.val ≠ some .EndOfFile :=
          kindAt_of_not_at toks s1 pos.val .EndOfFile ht (fun h => hb (hbb.mpr h))
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨a1, a2, trivial, trivial, a5, file_agrees_of st toks src pos x _ _
          (file_ag_no_none st toks src pos _ _ hev hk'), a7⟩
    | some hit =>
      simp only []
      step with at_kind_spec s1 hit.«end» .EndOfFile
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
      have ht := a1.1
      obtain ⟨vs, hsa, hmv⟩ := a6
      have hev := ev_run hsa
      obtain ⟨h31, h32, h33, h34⟩ := a3
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        have hk' := kindAt_of_at toks s1 hit.«end».val .EndOfFile ht hlt hkk
        have hlt' : hit.«end».val < toks.val.length := by rw [← ht]; exact hlt
        step with file_tail_spec toks hr s1 hit.value pos hit.«end» a1 h31 hlt' vs hmv as
          ⟨r2, s2, f1, f2, f3, f4⟩
        rcases f4 with ⟨rfl, hbig⟩ | ⟨id, i, rfl, hi, hid, hmean⟩
        · exact ⟨f1, a2.trans f2, trivial, trivial, trivial,
            file_agrees_of st toks src pos x _ _ hbig, trivial⟩
        · refine ⟨f1, a2.trans f2, ⟨by scalar_tac, by scalar_tac, hid⟩, ⟨by scalar_tac, by scalar_tac, ?_⟩,
            by rw [f3]; exact MemoCorrect.grow a5 f2.2,
            file_agrees_of st toks src pos x _ _ (file_ag_yes st toks src pos _ _ _ vs id i hev hk' hi hmean),
            by rw [f3]; exact a7⟩
          have hp1 : i.val - 1 = hit.«end».val := by scalar_tac
          simp only [hp1]
          exact (tok_kind_eq ht _ hlt').symm.trans hkk
      · rename_i hb
        step*
        have hk' : Spec.kindAt (specToks toks) hit.«end».val ≠ some .EndOfFile :=
          kindAt_of_not_at toks s1 hit.«end».val .EndOfFile ht (fun h => hb (hbb.mpr h))
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
        exact ⟨a1, a2, trivial, trivial, a5, file_agrees_of st toks src pos x _ _
          (file_ag_no_some st toks src pos _ _ _ vs hev hk'), a7⟩


theorem desc_file_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (g : RuleFn) (b : Usize) (hg : ∀ c, c.val + 1 = b.val → RawFile st toks src g c) :
    FileSpec st toks src (viaDescend g) b := by
  intro seeds s pos he hfit hgd hp hml hm hms
  by_cases hb : b.val = 0
  · refine WP.spec_mono (viaDescend_zero g src s pos b hb) ?_
    rintro ⟨r, s1⟩ ⟨rfl, o, rfl⟩
    refine ⟨hgd, Grow.refl _, trivial, trivial, trivial, ?_, trivial⟩
    simp only [Agrees, hb, Nat.zero_div]
    exact parseRule_zero st _ _ _ _
  · refine viaDescend_pos g src s pos b (by scalar_tac) (fun y hy => ?_)
    have hf : (y.val + 1) / 2 = b.val / 2 := by rw [hy]
    have h := hg y hy seeds s pos he hfit hgd hp hml hm hms
    rw [hf] at h
    exact h

theorem parse_file_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hS : ∀ c, c.val + 1 = b.val → ListSpec st toks src .statements statement.parse_statements c) :
    FileSpec st toks src statement.parse_file b := by
  rw [parse_file_eq]
  exact desc_file_step st toks src fileBody b (fun c hc => file_raw_step st toks src hr c (hS c hc))

end seedbed_python.parser
