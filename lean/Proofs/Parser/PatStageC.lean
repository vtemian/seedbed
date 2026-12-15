import Proofs.Parser.PatMapLeaf
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def callN (fN : PairFnT tree.NodeId) (src : Slice U8) (s : Parser) (i x : Usize)
    (K : Hit tree.NodeId → Parser → Result AltOut) : Result AltOut := do
  let (r, s1) ← fN src s i x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => do
      let r1 ← no_match tree.NodeId
      ok (r1, s1)
    | some hit => K hit s1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem callN_spec (Mv : tree.NodeId → Spec.Value → View → Prop) (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (N : Spec.Rule) (fN : PairFnT tree.NodeId) (s : Parser) (i x : Usize) (hf : f ≤ x.val / 2)
    (hC : fN src s i x ⦃ r s1 => CalleeOK Mv st toks src seeds N i (x.val / 2) s s1 r ⦄)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (K : Hit tree.NodeId → Parser → Result AltOut)
    (hK : ∀ s1 hit v, Good toks s1 → Grow s s1 → i.val ≤ hit.«end».val → hit.«end».val ≤ toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val →
      MemoSolid toks s1.memo.val → Mv hit.value v (viewOf s1) →
      SpecAns st (specSrc src) (specToks toks) N i.val (.matched v hit.«end».val) →
      K hit s1 ⦃ r s' => AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.val v]) hit.«end».val) f Q s1 r s' ⦄) :
    callN fN src s i x K ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n (.ref N :: rest) acc i.val) f Q s r s' ⦄ := by
  unfold callN
  step with hC as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g5, g6⟩ := h1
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
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      simp only [SQ_ref]
      cases err with
      | InvalidSyntax o =>
        exact eventually_bind (ev_run g6) (eventually_const (fun n => by simp [kont, resOf]))
      | TooDeep o =>
        show (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] i.val N).bind _ = none
        rw [run_none_of_parseRule (parseRule_none_le st _ _ hf g6)]
        rfl
      | TooLarge => exact g6
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      refine ⟨g1, g2, trivial, trivial, g5, ?_⟩
      simp only [SQ_ref]
      exact eventually_bind (ev_run g6) (eventually_const (fun n => by simp [kont, resOf]))
    | some hit =>
      simp only []
      obtain ⟨v, hsa, hmv⟩ := g6
      obtain ⟨hb1, hb2⟩ := g3 hit rfl
      obtain ⟨m1, m2⟩ := g5
      refine WP.spec_mono (hK s1 hit v g1 g2 hb1 hb2 m1 m2 hmv hsa) ?_
      rintro ⟨r, s'⟩ ⟨a1, a2, a3, a4, a5, a6⟩
      refine ⟨a1, g2.trans a2, a3, a4, a5, ?_⟩
      simp only [SQ_ref]
      exact agree_bind (K := fun n => kont st (specSrc src) (specToks toks) n rest acc)
        (a := Spec.Res.ok (.val v) hit.«end».val) (mono_run st _ _ i.val N)
        (by simpa [resOf] using ev_run hsa) a6


theorem callN_at (Mv : tree.NodeId → Spec.Value → View → Prop) (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (N : Spec.Rule) (fN : PairFnT tree.NodeId) (s : Parser) (i x : Usize) (p : Nat) (hp : i.val = p)
    (hf : f ≤ x.val / 2)
    (hC : fN src s i x ⦃ r s1 => CalleeOK Mv st toks src seeds N i (x.val / 2) s s1 r ⦄)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (K : Hit tree.NodeId → Parser → Result AltOut)
    (hK : ∀ s1 hit v, Good toks s1 → Grow s s1 → p ≤ hit.«end».val → hit.«end».val ≤ toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val →
      MemoSolid toks s1.memo.val → Mv hit.value v (viewOf s1) →
      K hit s1 ⦃ r s' => AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.val v]) hit.«end».val) f Q s1 r s' ⦄) :
    callN fN src s i x K ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n (.ref N :: rest) acc p) f Q s r s' ⦄ := by
  subst hp
  exact callN_spec Mv st toks src seeds pos f Q N fN s i x hf hC rest acc K
    (fun s1 hit v a1 a2 a3 a4 a5 a6 a7 _ => hK s1 hit v a1 a2 a3 a4 a5 a6 a7)



def callP (fN : PairFnT (alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId)) (src : Slice U8) (s : Parser) (i x : Usize)
    (K : Hit (alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId) → Parser → Result AltOut) : Result AltOut := do
  let (r, s1) ← fN src s i x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => do
      let r1 ← no_match tree.NodeId
      ok (r1, s1)
    | some hit => K hit s1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem callP_spec (Mv : (alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId) → Spec.Value → View → Prop) (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (N : Spec.Rule) (fN : PairFnT (alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId)) (s : Parser) (i x : Usize) (hf : f ≤ x.val / 2)
    (hC : fN src s i x ⦃ r s1 => CalleeOK Mv st toks src seeds N i (x.val / 2) s s1 r ⦄)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (K : Hit (alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId) → Parser → Result AltOut)
    (hK : ∀ s1 hit v, Good toks s1 → Grow s s1 → i.val ≤ hit.«end».val → hit.«end».val ≤ toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val →
      MemoSolid toks s1.memo.val → Mv hit.value v (viewOf s1) →
      SpecAns st (specSrc src) (specToks toks) N i.val (.matched v hit.«end».val) →
      K hit s1 ⦃ r s' => AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.val v]) hit.«end».val) f Q s1 r s' ⦄) :
    callP fN src s i x K ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n (.ref N :: rest) acc i.val) f Q s r s' ⦄ := by
  unfold callP
  step with hC as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g5, g6⟩ := h1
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
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      simp only [SQ_ref]
      cases err with
      | InvalidSyntax o =>
        exact eventually_bind (ev_run g6) (eventually_const (fun n => by simp [kont, resOf]))
      | TooDeep o =>
        show (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] i.val N).bind _ = none
        rw [run_none_of_parseRule (parseRule_none_le st _ _ hf g6)]
        rfl
      | TooLarge => exact g6
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      refine ⟨g1, g2, trivial, trivial, g5, ?_⟩
      simp only [SQ_ref]
      exact eventually_bind (ev_run g6) (eventually_const (fun n => by simp [kont, resOf]))
    | some hit =>
      simp only []
      obtain ⟨v, hsa, hmv⟩ := g6
      obtain ⟨hb1, hb2⟩ := g3 hit rfl
      obtain ⟨m1, m2⟩ := g5
      refine WP.spec_mono (hK s1 hit v g1 g2 hb1 hb2 m1 m2 hmv hsa) ?_
      rintro ⟨r, s'⟩ ⟨a1, a2, a3, a4, a5, a6⟩
      refine ⟨a1, g2.trans a2, a3, a4, a5, ?_⟩
      simp only [SQ_ref]
      exact agree_bind (K := fun n => kont st (specSrc src) (specToks toks) n rest acc)
        (a := Spec.Res.ok (.val v) hit.«end».val) (mono_run st _ _ i.val N)
        (by simpa [resOf] using ev_run hsa) a6


theorem callP_at (Mv : (alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId) → Spec.Value → View → Prop) (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (N : Spec.Rule) (fN : PairFnT (alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId)) (s : Parser) (i x : Usize) (p : Nat) (hp : i.val = p)
    (hf : f ≤ x.val / 2)
    (hC : fN src s i x ⦃ r s1 => CalleeOK Mv st toks src seeds N i (x.val / 2) s s1 r ⦄)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (K : Hit (alloc.vec.Vec (Option tree.NodeId) × alloc.vec.Vec tree.NodeId) → Parser → Result AltOut)
    (hK : ∀ s1 hit v, Good toks s1 → Grow s s1 → p ≤ hit.«end».val → hit.«end».val ≤ toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val →
      MemoSolid toks s1.memo.val → Mv hit.value v (viewOf s1) →
      K hit s1 ⦃ r s' => AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.val v]) hit.«end».val) f Q s1 r s' ⦄) :
    callP fN src s i x K ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n (.ref N :: rest) acc p) f Q s r s' ⦄ := by
  subst hp
  exact callP_spec Mv st toks src seeds pos f Q N fN s i x hf hC rest acc K
    (fun s1 hit v a1 a2 a3 a4 a5 a6 a7 _ => hK s1 hit v a1 a2 a3 a4 a5 a6 a7)



def callV (fN : PairFnT (alloc.vec.Vec tree.NodeId)) (src : Slice U8) (s : Parser) (i x : Usize)
    (K : Hit (alloc.vec.Vec tree.NodeId) → Parser → Result AltOut) : Result AltOut := do
  let (r, s1) ← fN src s i x
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | none => do
      let r1 ← no_match tree.NodeId
      ok (r1, s1)
    | some hit => K hit s1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
    ok (r1, s1)

theorem callV_spec (Mv : (alloc.vec.Vec tree.NodeId) → Spec.Value → View → Prop) (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (N : Spec.Rule) (fN : PairFnT (alloc.vec.Vec tree.NodeId)) (s : Parser) (i x : Usize) (hf : f ≤ x.val / 2)
    (hC : fN src s i x ⦃ r s1 => CalleeOK Mv st toks src seeds N i (x.val / 2) s s1 r ⦄)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (K : Hit (alloc.vec.Vec tree.NodeId) → Parser → Result AltOut)
    (hK : ∀ s1 hit v, Good toks s1 → Grow s s1 → i.val ≤ hit.«end».val → hit.«end».val ≤ toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val →
      MemoSolid toks s1.memo.val → Mv hit.value v (viewOf s1) →
      SpecAns st (specSrc src) (specToks toks) N i.val (.matched v hit.«end».val) →
      K hit s1 ⦃ r s' => AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.val v]) hit.«end».val) f Q s1 r s' ⦄) :
    callV fN src s i x K ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n (.ref N :: rest) acc i.val) f Q s r s' ⦄ := by
  unfold callV
  step with hC as ⟨r1, s1, h1⟩
  obtain ⟨g1, g2, g3, g5, g6⟩ := h1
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
      refine ⟨g1, g2, trivial, trivial, trivial, ?_⟩
      simp only [SQ_ref]
      cases err with
      | InvalidSyntax o =>
        exact eventually_bind (ev_run g6) (eventually_const (fun n => by simp [kont, resOf]))
      | TooDeep o =>
        show (Spec.run (Spec.grammar st) (specSrc src) (specToks toks) f [] i.val N).bind _ = none
        rw [run_none_of_parseRule (parseRule_none_le st _ _ hf g6)]
        rfl
      | TooLarge => exact g6
  | Continue val1 =>
    simp only [unbranch] at hcf1
    subst hcf1
    cases val1 with
    | none =>
      simp only []
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      refine ⟨g1, g2, trivial, trivial, g5, ?_⟩
      simp only [SQ_ref]
      exact eventually_bind (ev_run g6) (eventually_const (fun n => by simp [kont, resOf]))
    | some hit =>
      simp only []
      obtain ⟨v, hsa, hmv⟩ := g6
      obtain ⟨hb1, hb2⟩ := g3 hit rfl
      obtain ⟨m1, m2⟩ := g5
      refine WP.spec_mono (hK s1 hit v g1 g2 hb1 hb2 m1 m2 hmv hsa) ?_
      rintro ⟨r, s'⟩ ⟨a1, a2, a3, a4, a5, a6⟩
      refine ⟨a1, g2.trans a2, a3, a4, a5, ?_⟩
      simp only [SQ_ref]
      exact agree_bind (K := fun n => kont st (specSrc src) (specToks toks) n rest acc)
        (a := Spec.Res.ok (.val v) hit.«end».val) (mono_run st _ _ i.val N)
        (by simpa [resOf] using ev_run hsa) a6


theorem callV_at (Mv : (alloc.vec.Vec tree.NodeId) → Spec.Value → View → Prop) (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (N : Spec.Rule) (fN : PairFnT (alloc.vec.Vec tree.NodeId)) (s : Parser) (i x : Usize) (p : Nat) (hp : i.val = p)
    (hf : f ≤ x.val / 2)
    (hC : fN src s i x ⦃ r s1 => CalleeOK Mv st toks src seeds N i (x.val / 2) s s1 r ⦄)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (K : Hit (alloc.vec.Vec tree.NodeId) → Parser → Result AltOut)
    (hK : ∀ s1 hit v, Good toks s1 → Grow s s1 → p ≤ hit.«end».val → hit.«end».val ≤ toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val →
      MemoSolid toks s1.memo.val → Mv hit.value v (viewOf s1) →
      K hit s1 ⦃ r s' => AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.val v]) hit.«end».val) f Q s1 r s' ⦄) :
    callV fN src s i x K ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n (.ref N :: rest) acc p) f Q s r s' ⦄ := by
  subst hp
  exact callV_spec Mv st toks src seeds pos f Q N fN s i x hf hC rest acc K
    (fun s1 hit v a1 a2 a3 a4 a5 a6 a7 _ => hK s1 hit v a1 a2 a3 a4 a5 a6 a7)


end seedbed_python.parser
