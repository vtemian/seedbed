import Proofs.Parser.AssignmentLoop
import Proofs.Parser.StarExpressions
import Proofs.Parser.Lookahead
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem SQ_nah (n : Nat) (k : token.TokenKind) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st src toks n (.notAhead (.tok k) :: rest) acc q =
      if Spec.kindAt toks q = some k then some .fail else SQ st src toks n rest (acc ++ [.empty]) q := by
  by_cases h : Spec.kindAt toks q = some k
  · simp [SQ, Spec.execSeq, Spec.exec, Spec.notAheadRes, h]
  · simp [SQ, Spec.execSeq, Spec.exec, Spec.notAheadRes, h, Spec.Peg.isCut]

theorem SQ_optnever (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st src toks n [.opt Spec.Peg.never] acc q = some (.ok (.seq (acc ++ [.opt none])) q) := by
  simp [SQ, Spec.execSeq, Spec.exec, Spec.Peg.never, Spec.optRes, Spec.execChoice]

end

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
  (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))

theorem sq_plus_item (n : Nat) (q : Nat) :
    SQ st (specSrc src) (specToks toks) n (.plus assignItem :: rest) acc q =
      ((Spec.iterate (StepT st src toks n) (toks.val.length + 1) q []).map Spec.plusRes).bind
        (plusKR st (specSrc src) (specToks toks) n rest acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, hl]
  congr 1
  funext res
  cases res <;> simp [plusKR, SQ, Spec.Peg.isCut]

theorem plusT_fail (q e : Nat)
    (h : IterAns (StepT st src toks) toks.val.length [] q (.ok (.list []) e)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.plus assignItem :: rest) acc q) .fail := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_item, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusKR]

theorem plusT_error (q : Nat) (h : IterAns (StepT st src toks) toks.val.length [] q .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.plus assignItem :: rest) acc q) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_item, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusKR]

theorem plusT_none (q f : Nat) (h : IterNone (StepT st src toks) f [] q) :
    SQ st (specSrc src) (specToks toks) f (.plus assignItem :: rest) acc q = none := by
  rw [sq_plus_item, h (toks.val.length + 1)]
  rfl

theorem plusT_agree (q e : Nat) (a : Spec.PTree Spec.Value) (rs : List (Spec.PTree Spec.Value)) (f : Nat)
    {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop} {L : Prop}
    {r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError}
    (h : IterAns (StepT st src toks) toks.val.length [] q (.ok (.list (a :: rs)) e))
    (hr : Agree (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list (a :: rs)]) e) f Q L r) :
    Agree (fun n => SQ st (specSrc src) (specToks toks) n (.plus assignItem :: rest) acc q) f Q L r := by
  have hmono : Mono (fun n => (Spec.iterate (StepT st src toks n) (toks.val.length + 1) q []).map
      Spec.plusRes) := fun n m hnm =>
    Spec.Le.map _ (Spec.iterate_le (fun q' => cx_mono st (specSrc src) (specToks toks) q' assignItem n m hnm)
      _ _ (Nat.le_refl _) q [])
  have hev : Eventually (fun n => (Spec.iterate (StepT st src toks n) (toks.val.length + 1) q []).map
      Spec.plusRes) (.ok (.list (a :: rs)) e) := by
    obtain ⟨n₀, hn⟩ := h
    refine ⟨n₀, fun n hn' => ?_⟩
    simp only [hn n (toks.val.length + 1) hn' (by scalar_tac), Option.map_some, Spec.plusRes]
  have e : (fun n => SQ st (specSrc src) (specToks toks) n (.plus assignItem :: rest) acc q) = fun n =>
      ((Spec.iterate (StepT st src toks n) (toks.val.length + 1) q []).map Spec.plusRes).bind
        (plusKR st (specSrc src) (specToks toks) n rest acc) := funext (fun n => sq_plus_item st src toks rest acc n q)
  rw [e]
  exact agree_bind hmono hev (by simpa only [plusKR] using hr)

end

def chainTail (pos : Usize) (items : alloc.vec.Vec tree.NodeId) (value : Hit tree.NodeId) (s2 : Parser) :
    StepOut := do
  let b ← parser.«at» s2 value.«end» token.TokenKind.Equal
  if b
  then
    let r2 ← no_match tree.NodeId
    ok (r2, s2)
  else
    let s := alloc.vec.Vec.deref items
    let (r2, s3) ← action.add_list s2 s
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      action.finish s3 (tree.NodeKind.Stmt (tree.Stmt.Assign val2 value.value none)) pos value.«end»
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r3, s3)

def chainAfter (src : Slice U8) (pos y : Usize) (val : Sequence) (s1 : Parser) : StepOut :=
  if val.«end» = pos
  then do
    let r1 ← no_match tree.NodeId
    ok (r1, s1)
  else refK statement.parse_annotated_rhs src s1 val.«end» y (chainTail pos val.items)

def chainBody : RuleFn := fun src s pos y => do
  let (r, s1) ←
    statement.repeat_assigned_target src s y { items := (alloc.vec.Vec.new tree.NodeId), «end» := pos }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => chainAfter src pos y val s1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem chained_assignment_eq : statement.chained_assignment = chainBody := by
  funext src s pos y
  rw [statement.chained_assignment]
  unfold chainBody chainAfter chainTail refK
  rfl

theorem chain_tail_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (hr : Room toks) (pos : Usize) (f : Nat) (items : alloc.vec.Vec tree.NodeId) (ids : List tree.NodeId)
    (acc' : List (Spec.PTree Spec.Value)) (value : Hit tree.NodeId) (vv : Spec.Node)
    (s2 : Parser) (hg : Good toks s2) (_hml : s2.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s2) s2.memo.val)
    (hms : MemoSolid toks s2.memo.val) (hitems : items.val = ids)
    (hcol : CollectsT (viewOf s2) ids acc') (hmv : Means (viewOf s2) value.value vv)
    (hlo : pos.val < value.«end».val) (hle : value.«end».val ≤ toks.val.length)
    (hsol : SolidEnd toks value.«end».val) :
    chainTail pos items value s2 ⦃ r s' => AltPost st toks src seeds pos
      (fun n => kont st (specSrc src) (specToks toks) n
        [.notAhead (.tok .Equal), .opt Spec.Peg.never] [.list acc'] (.ok (.val (.node vv)) value.«end».val)) f
      (fun nodes t hit' => ActQ st (specSrc src) (specToks toks) .assignment pos.val nodes (.alt 2 t) hit')
      s2 r s' ⦄ := by
  have ht := hg.1
  unfold chainTail
  step with at_kind_spec s2 value.«end» .Equal (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨b1, hb1⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hb1.mp hb
    have hk' := kindAt_of_at toks s2 value.«end».val .Equal ht hlt hkk
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩,
      eventually_const (fun n => by simp [kont, SQ_nah, hk'])⟩
  · rename_i hb
    have hk' := kindAt_of_not_at toks s2 value.«end».val .Equal ht (fun h => hb (hb1.mpr h))
    step with add_list_content toks s2 (alloc.vec.Vec.deref items) hg hr as ⟨r2, s3, g1, g2, g3, g4, g5⟩
    step as ⟨cf2, hcf2⟩
    cases cf2 with
    | Break residual =>
      cases residual with
      | Ok y' => exact nomatch y'
      | Err e =>
        simp only [unbranch] at hcf2
        subst hcf2
        step*
        obtain ⟨he', hbig⟩ := g4 e rfl
        subst he'
        obtain rfl := ‹_ = core.result.Result.Err (resErr _)›
        exact ⟨g1, g2, trivial, trivial, trivial, hbig⟩
    | Continue val2 =>
      simp only [unbranch] at hcf2
      subst hcf2
      simp only []
      obtain ⟨e2, st2, ln2⟩ := g5 val2 rfl
      step with finish_range toks s3 _ pos value.«end» g1 hr hlo hle as ⟨r4, s4, f1, f2, f3, f4⟩
      have hgrow : (viewOf s2).Sub (viewOf s3) := by
        rw [e2]
        exact ⟨List.prefix_refl _, by simp, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩
      have hm4 : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s4) s4.memo.val := by
        rw [f3, g3]; exact (hm.grow (g2.2.trans f2.2))
      have hms4 : MemoSolid toks s4.memo.val := by rw [f3, g3]; exact hms
      rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, hpl', hel, hn3⟩
      · exact ⟨f1, g2.trans f2, trivial, trivial, trivial, hlen⟩
      · obtain ⟨hs0, hs1, hs2⟩ := hsol
        have hF : Eventually (fun n => kont st (specSrc src) (specToks toks) n
            [.notAhead (.tok .Equal), .opt Spec.Peg.never] [.list acc'] (.ok (.val (.node vv)) value.«end».val))
            (.ok (.seq [.list acc', .val (.node vv), .empty, .opt none]) value.«end».val) :=
          eventually_const (fun n => by simp [kont, SQ_nah, SQ_optnever, hk'])
        refine ⟨f1, g2.trans f2, ⟨by scalar_tac, hle, by rw [viewOf_nodes hn3]; simp [hid]⟩,
          ⟨hs0, hs1, hs2⟩, ⟨hm4, hms4⟩, .seq [.list acc', .val (.node vv), .empty, .opt none], hF, ?_⟩
        refine ⟨.assign (Spec.firsts acc') vv (Spec.extra (specToks toks) pos.val value.«end».val), ?_, ?_⟩
        · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.assignmentAction]
        · rw [extra_range toks pos.val value.«end».val hpl' hel hs0 hs2, hn3]
          obtain ⟨K, hK⟩ := (hcol.grow hgrow).mapM
          obtain ⟨kv, hkv⟩ := hmv.grow hgrow
          have hs : slice (viewOf s3).lists val2.start.val val2.len.val = some ids := by
            rw [e2]
            simp only [st2, ln2, vec_deref_length, hitems]
            have := slice_append (viewOf s2).lists ids
            simpa [e2, st2, ln2, alloc.vec.Vec.deref, hitems] using this
          have hmm : ids.mapM (meaning (viewOf s3) (max K kv)) = some (Spec.firsts acc') :=
            hK (max K kv) (Nat.le_max_left _ _)
          exact assign_means (viewOf s3) id value.value val2 ids none _ (Spec.firsts acc') vv (max K kv)
            (by rw [hid]; rfl) hs hmm
            (meaning_le_gen (View.Sub.refl _) kv _ (Nat.le_max_right _ _) _ _ hkv)

end seedbed_python.parser
