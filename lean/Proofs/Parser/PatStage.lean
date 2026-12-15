import Proofs.Parser.KeywordPatternAlt
import Proofs.Parser.PositionalPatterns
import Proofs.Parser.DoubleStarPattern
import Proofs.Parser.FstringFieldAlt
import Proofs.Parser.FstringOpt
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev AltOut := core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser

def tokS (s : Parser) (q : Usize) (k : token.TokenKind) (K : Result AltOut) : Result AltOut := do
  let b ← parser.«at» s q k
  if b
  then K
  else do
    let r ← no_match tree.NodeId
    ok (r, s)

def optS (s : Parser) (q : Usize) (k : token.TokenKind) (K : Usize → Result AltOut) :
    Result AltOut := do
  let e ← parser.optional s q k
  K e

def callS {T : Type} (fN : PairFnT T) (src : Slice U8) (s : Parser) (i x : Usize)
    (K : Hit T → Parser → Result AltOut) : Result AltOut := do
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

def AgreesM {T : Type} (Mv : T → Spec.Value → View → Prop) (st : Spec.Stubs) (src : List Nat)
    (toks : List Spec.Tok) (rule : Spec.Rule) (p fuel : Nat) (nodes : View) :
    core.result.Result (Option (Hit T)) error.ParseError → Prop
  | .Ok none => SpecAns st src toks rule p .noMatch
  | .Ok (some hit) => ∃ v, SpecAns st src toks rule p (.matched v hit.«end».val) ∧
    Mv hit.value v nodes
  | .Err (.InvalidSyntax _) => SpecAns st src toks rule p .error
  | .Err (.TooDeep _) => Spec.parseRule (Spec.grammar st) src toks fuel rule p = none
  | .Err .TooLarge => nodes.Big

def CalleeOK {T : Type} (Mv : T → Spec.Value → View → Prop) (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds) (N : Spec.Rule) (q : Usize)
    (fuel : Nat) (s s1 : Parser) (r : core.result.Result (Option (Hit T)) error.ParseError) : Prop :=
  Good toks s1 ∧ Grow s s1 ∧
    (∀ hit, r = .Ok (some hit) → q.val ≤ hit.«end».val ∧ hit.«end».val ≤ toks.val.length) ∧
    IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val ∧
      MemoSolid toks s1.memo.val) ∧
    AgreesM Mv st (specSrc src) (specToks toks) N q.val fuel (viewOf s1) r

theorem AltPost.grow (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (F : Nat → Option (Spec.Res Spec.Value)) (f : Nat)
    (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop) (s s1 s' : Parser)
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError)
    (hg : Grow s s1) (h : AltPost st toks src seeds pos F f Q s1 r s') :
    AltPost st toks src seeds pos F f Q s r s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  exact ⟨a1, hg.trans a2, a3, a4, a5, a6⟩

theorem tokS_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (k : token.TokenKind) (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k)
    (hne : k ≠ .EndOfFile) (he : EndsEof toks) (s : Parser) (hg : Good toks s)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) (q : Usize) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (K : Result AltOut)
    (hK : Spec.kindAt (specToks toks) q.val = some k → q.val + 1 < toks.val.length →
      K ⦃ r s' => AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.tok q.val]) (q.val + 1)) f Q s r s' ⦄) :
    tokS s q k K ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n (.tok k :: rest) acc q.val) f Q s r s' ⦄ := by
  have ht := hg.1
  unfold tokS
  step with at_kind_spec s q k hk as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s q.val k ht hlt hkk
    have hnext := next_lt_at he ht hlt hkk hne
    refine WP.spec_mono (hK hk' hnext) ?_
    rintro ⟨r, s'⟩ ⟨a1, a2, a3, a4, a5, a6⟩
    refine ⟨a1, a2, a3, a4, a5, ?_⟩
    simp only [SQ_tok, hk', ↓reduceIte]
    exact a6
  · rename_i hb
    have hk' := kindAt_of_not_at toks s q.val k ht (fun h => hb (hbb.mpr h))
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp [SQ_tok, hk'])⟩

theorem optS_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (k : token.TokenKind) (hk : ∀ k', k'.read_discriminant = k.read_discriminant ↔ k' = k)
    (s : Parser) (hg : Good toks s) (q : Usize) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) (K : Usize → Result AltOut)
    (hy : ∀ e : Usize, e.val = q.val + 1 → Spec.kindAt (specToks toks) q.val = some k →
      K e ⦃ r s' => AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.opt (some (.tok q.val))]) (q.val + 1))
        f Q s r s' ⦄)
    (hn : ∀ e : Usize, e.val = q.val → Spec.kindAt (specToks toks) q.val ≠ some k →
      K e ⦃ r s' => AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.opt none]) q.val) f Q s r s' ⦄) :
    optS s q k K ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n (.opt (.tok k) :: rest) acc q.val) f Q s r s' ⦄ := by
  have ht := hg.1
  unfold optS
  step with optional_exact s q k hk as ⟨e, he⟩
  rcases he with ⟨⟨hlt, hkk⟩, he⟩ | ⟨hno, he⟩
  · have hk' := kindAt_of_at toks s q.val k ht hlt hkk
    refine WP.spec_mono (hy e he hk') ?_
    rintro ⟨r, s'⟩ ⟨a1, a2, a3, a4, a5, a6⟩
    refine ⟨a1, a2, a3, a4, a5, ?_⟩
    simp only [SQ_opt_tok, hk', ↓reduceIte]
    exact a6
  · have hk' := kindAt_of_not_at toks s q.val k ht hno
    refine WP.spec_mono (hn e he hk') ?_
    rintro ⟨r, s'⟩ ⟨a1, a2, a3, a4, a5, a6⟩
    refine ⟨a1, a2, a3, a4, a5, ?_⟩
    simp only [SQ_opt_tok, hk', ↓reduceIte]
    exact a6

theorem callS_spec {T : Type} (Mv : T → Spec.Value → View → Prop) (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (pos : Usize) (f : Nat) (Q : View → Spec.PTree Spec.Value → Hit tree.NodeId → Prop)
    (N : Spec.Rule) (fN : PairFnT T) (s : Parser) (i x : Usize) (hf : f ≤ x.val / 2)
    (hC : fN src s i x ⦃ r s1 => CalleeOK Mv st toks src seeds N i (x.val / 2) s s1 r ⦄)
    (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (K : Hit T → Parser → Result AltOut)
    (hK : ∀ s1 hit v, Good toks s1 → Grow s s1 → i.val ≤ hit.«end».val → hit.«end».val ≤ toks.val.length →
      MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s1) s1.memo.val →
      MemoSolid toks s1.memo.val → Mv hit.value v (viewOf s1) →
      SpecAns st (specSrc src) (specToks toks) N i.val (.matched v hit.«end».val) →
      K hit s1 ⦃ r s' => AltPost st toks src seeds pos
        (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.val v]) hit.«end».val) f Q s1 r s' ⦄) :
    callS fN src s i x K ⦃ r s' => AltPost st toks src seeds pos
      (fun n => SQ st (specSrc src) (specToks toks) n (.ref N :: rest) acc i.val) f Q s r s' ⦄ := by
  unfold callS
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

end seedbed_python.parser
