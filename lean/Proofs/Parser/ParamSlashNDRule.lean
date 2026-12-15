import Proofs.Parser.ParamSlashND
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)

theorem SQ_plus_ref_k (N : Spec.Rule) (n : Nat) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st (specSrc src) (specToks toks) n (.plus (.ref N) :: rest) acc q =
      ((Spec.iterate (StepN st src toks N n) (toks.val.length + 1) q []).map Spec.plusRes).bind
        (kont st (specSrc src) (specToks toks) n rest acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, Spec.seedFor, hl]
  congr 1
  funext res
  cases res <;> simp [kont, SQ, Spec.Peg.isCut]

def slashAltK (K : FollowKit) (rP : Spec.Rule) (follow : K.F) : Spec.Peg Spec.Rule :=
  .seq (.plus (.ref rP) :: .tok .Slash :: K.pegs follow)

variable (K : FollowKit) (rP : Spec.Rule)

theorem slash_eqK (follow : K.F) (n pos : Nat) :
    cx st (specSrc src) (specToks toks) pos n (slashAltK K rP follow) =
      ((Spec.iterate (StepN st src toks rP n) (toks.val.length + 1) pos []).map
        Spec.plusRes).bind
        (kont st (specSrc src) (specToks toks) n (.tok .Slash :: K.pegs follow) []) := by
  rw [slashAltK, cx_seq, SQ_plus_ref_k]

theorem slash_okK (follow : K.F) (pos e : Nat) (a : Spec.PTree Spec.Value)
    (rest : List (Spec.PTree Spec.Value))
    (h : IterAns (StepN st src toks rP) toks.val.length [] pos (.ok (.list (a :: rest)) e))
    (h1 : Spec.kindAt (specToks toks) e = some .Slash)
    (h2 : Spec.kindAt (specToks toks) (e + 1) = some (K.kind follow)) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashAltK K rP follow))
      (.ok (.seq ([.list (a :: rest), .tok e] ++ K.tails follow (e + 1))) (e + 1 + K.w follow)) := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [slash_eqK, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, kont, SQ_tok, h1, sq_follow_k, h2]

theorem slash_fail_emptyK (follow : K.F) (pos e : Nat)
    (h : IterAns (StepN st src toks rP) toks.val.length [] pos (.ok (.list []) e)) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashAltK K rP follow)) .fail := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [slash_eqK, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, kont]

theorem slash_fail_slashK (follow : K.F) (pos e : Nat) (a : Spec.PTree Spec.Value)
    (rest : List (Spec.PTree Spec.Value))
    (h : IterAns (StepN st src toks rP) toks.val.length [] pos (.ok (.list (a :: rest)) e))
    (h1 : Spec.kindAt (specToks toks) e ≠ some .Slash) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashAltK K rP follow)) .fail := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [slash_eqK, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, kont, SQ_tok, h1]

theorem slash_fail_followK (follow : K.F) (pos e : Nat) (a : Spec.PTree Spec.Value)
    (rest : List (Spec.PTree Spec.Value))
    (h : IterAns (StepN st src toks rP) toks.val.length [] pos (.ok (.list (a :: rest)) e))
    (h1 : Spec.kindAt (specToks toks) e = some .Slash)
    (h2 : Spec.kindAt (specToks toks) (e + 1) ≠ some (K.kind follow)) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashAltK K rP follow)) .fail := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [slash_eqK, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, kont, SQ_tok, h1, sq_follow_k, h2]

theorem slash_errorK (follow : K.F) (pos : Nat)
    (h : IterAns (StepN st src toks rP) toks.val.length [] pos .error) :
    Eventually (fun n => cx st (specSrc src) (specToks toks) pos n (slashAltK K rP follow)) .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [slash_eqK, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, kont]

theorem slash_noneK (follow : K.F) (pos f : Nat)
    (h : IterNone (StepN st src toks rP) f [] pos) :
    cx st (specSrc src) (specToks toks) pos f (slashAltK K rP follow) = none := by
  rw [slash_eqK, h (toks.val.length + 1)]
  rfl

end

def slashThenK (K : FollowKit) (fLoop : LoopFn) (follow : K.F) : ListFn := fun source state pos budget => do
  let (r, state1) ←
    fLoop source state budget { items := (alloc.vec.Vec.new tree.NodeId), «end» := pos }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val.«end» = pos
    then
      let r1 ← no_match (alloc.vec.Vec tree.NodeId)
      ok (r1, state1)
    else
      let b ← parser.«at» state1 val.«end» token.TokenKind.Slash
      if b
      then
        let i ← val.«end» + 1#usize
        let b1 ← K.follows state1 i follow
        if b1
        then
          let i1 ← K.width follow
          let i2 ← i + i1
          let r1 ← matched val.items i2
          ok (r1, state1)
        else
          let r1 ← no_match (alloc.vec.Vec tree.NodeId)
          ok (r1, state1)
      else
        let r1 ← no_match (alloc.vec.Vec tree.NodeId)
        ok (r1, state1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit (alloc.vec.Vec tree.NodeId)))
        (core.convert.FromSame error.ParseError) residual
    ok (r1, state1)

theorem slash_then_altK (K : FollowKit) (rP rS : Spec.Rule) (fP : RuleFn) (fLoop : LoopFn)
    (loop_eq : ∀ src s y q, fLoop src s y q = ndLoopBody fP fLoop src s y q)
    (hrank : rank rP < rank rS)
    (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (i : Nat) (follow : K.F) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hr : Room toks) (he : EndsEof toks) (hp : pos.val < toks.val.length)
    (hfit : SeedsFit rS seeds pos.val)
    (hact : ∀ q items e1 e2, (Spec.grammar st).action (specSrc src) (specToks toks)
      rS pos.val q (.alt i (.seq ([.list items, .tok e1] ++ K.tails follow e2))) =
        .nodes (Spec.nodesOf items))
    (hP : RuleSpec st toks src rP fP x) :
    AltSpecV st toks src seeds pos (slashThenK K fLoop follow) x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n (slashAltK K rP follow)) f
      (fun nodes t hit => ActQL st (specSrc src) (specToks toks) rS pos.val nodes
        (.alt i t) hit) := by
  intro s hg hml hm hms
  unfold slashThenK
  step with repeat_nd_loop_stepK rP fP fLoop loop_eq st toks src seeds hr he x f pos hf
    (fun e he' => by
      rcases Nat.eq_or_lt_of_le he' with h | h
      · rw [← h]; exact SeedsFit.lower hfit hrank
      · exact SeedsFit.later (SeedsFit.lower hfit hrank) h)
    hP (toks.val.length - pos.val + 1) s ⟨alloc.vec.Vec.new tree.NodeId, pos⟩ [] (by simp only []; scalar_tac)
    (Nat.le_refl _) hp (by unfold SeqL; simp [alloc.vec.Vec.new]; scalar_tac) hg hml hm hms as ⟨r1, s1, g1, g2, g3⟩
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
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      cases e with
      | InvalidSyntax o => exact slash_errorK st src toks K rP follow _ g3
      | TooDeep o => exact slash_noneK st src toks K rP follow _ _ g3
      | TooLarge => exact g3
  | Continue q =>
    simp only [unbranch] at hcf
    subst hcf
    obtain ⟨c1, c2, c3, c4, c5, ids, acc', c6, c7, c8, c9, c10⟩ := g3
    simp only [] at c1 c2 c3 c6 c8 c9 c10
    have hnew : (alloc.vec.Vec.new tree.NodeId).val = [] := rfl
    rw [hnew, List.nil_append] at c6
    simp only [List.nil_append] at c10
    by_cases hend : q.«end» = pos
    · simp only [hend, ↓reduceIte]
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
      have hacc : acc' = [] := by
        by_contra hne
        have := c9 hne
        rw [hend] at this
        exact absurd this (Nat.lt_irrefl _)
      subst hacc
      exact ⟨g1, g2, trivial, trivial, ⟨c4, c5⟩, slash_fail_emptyK st src toks K rP follow _ _ (by simpa using c10)⟩
    · have hne := hend
      simp only [hend, ↓reduceIte]
      obtain ⟨a', rest, hacc⟩ : ∃ a' rest, acc' = a' :: rest := by
        cases acc' with
        | nil => exact absurd (by scalar_tac) hne
        | cons a rest => exact ⟨a, rest, rfl⟩
      subst hacc
      have hmeans := c7.meansAll
      rw [← c6] at hmeans
      have hsol : NotEof toks q.«end».val := by
        rcases c3 with h | h
        · exact absurd (by scalar_tac) hne
        · exact notEof_of_solid h
      have hqlt : q.«end».val < toks.val.length := notEof_lt he hsol
      have c10' : IterAns (StepN st src toks rP) toks.val.length [] pos.val
          (.ok (.list (a' :: rest)) q.«end».val) := by simpa using c10
      have ht1 : s1.tokens = toks := g1.1
      step with at_kind_spec s1 q.«end» .Slash
        (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
      split
      · rename_i hb
        obtain ⟨hlt, hkk⟩ := hbb.mp hb
        have hk' := kindAt_of_at _ s1 q.«end».val .Slash ht1 hlt hkk
        step as ⟨i0, hi0⟩
        step with K.follows_exact s1 i0 follow as ⟨bb2, hbb2⟩
        split
        · rename_i hb2
          obtain ⟨hlt2, hkk2⟩ := hbb2.mp hb2
          have hk2 := kindAt_of_at _ s1 i0.val (K.kind follow) ht1 hlt2 hkk2
          rw [hi0] at hk2
          have hlt2' : i0.val < toks.val.length := by rw [← ht1]; exact hlt2
          step with K.width_exact follow as ⟨w, hw⟩
          have hw1 : w.val ≤ 1 := by rw [hw]; exact K.w_le follow
          step as ⟨i2, hi2⟩
          step as ⟨r2, hr2⟩
          subst hr2
          have hi2' : i2.val = q.«end».val + 1 + K.w follow := by rw [hi2, hw, hi0]
          have hle : i2.val ≤ toks.val.length := by scalar_tac
          have hkf : ∀ (j : Nat) (hj : j < toks.val.length), j = i0.val →
              (toks.val[j]).kind = K.kind follow := by
            intro j hj h
            subst h
            simpa [ht1] using hkk2
          have hkS : (toks.val[q.«end».val]'hqlt).kind = .Slash := by simpa [ht1] using hkk
          have hso := solid_follow_k K toks follow (q.«end».val + 1) (by scalar_tac)
            (hkf (q.«end».val + 1) (by scalar_tac) hi0.symm)
            ⟨by simp, by simp only [Nat.add_sub_cancel]; exact hqlt,
              by simp [hkS, Spec.isLayoutKind]⟩
          refine ⟨g1, g2, ⟨by scalar_tac, hle,
            Or.inl (by have := c1.1; rw [c6]; scalar_tac), ?_⟩, ?_,
            ⟨c4, c5⟩, ⟨.seq ([.list (a' :: rest), .tok q.«end».val] ++ K.tails follow (q.«end».val + 1)),
              ?_, Spec.nodesOf (a' :: rest), hact _ _ _ _, ?_⟩⟩
          · exact fun id hid => by simpa [viewOf, treeView] using MeansAll.lt hmeans id hid
          · exact notEof_of_solid (by rw [hi2']; exact hso)
          · rw [hi2']
            exact slash_okK st src toks K rP follow _ _ a' rest c10' hk' hk2
          · exact hmeans
        · rename_i hb2
          have hk2 := kindAt_of_not_at _ s1 i0.val (K.kind follow) ht1 (fun h => hb2 (hbb2.mpr h))
          rw [hi0] at hk2
          step*
          obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
          exact ⟨g1, g2, trivial, trivial, ⟨c4, c5⟩, slash_fail_followK st src toks K rP follow _ _ a' rest c10' hk' hk2⟩
      · rename_i hb
        have hk' := kindAt_of_not_at _ s1 q.«end».val .Slash ht1 (fun h => hb (hbb.mpr h))
        step*
        obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit (alloc.vec.Vec tree.NodeId)))›
        exact ⟨g1, g2, trivial, trivial, ⟨c4, c5⟩, slash_fail_slashK st src toks K rP follow _ _ a' rest c10' hk'⟩

end seedbed_python.parser
