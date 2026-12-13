import Proofs.Parser.StarExpressions
import Proofs.Parser.CmpContent
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev PairFn := Slice U8 → Parser → Usize → Usize →
  Result (core.result.Result (Option (Hit (tree.CmpOperator × tree.NodeId))) error.ParseError × Parser)

def HitOkP (toks : alloc.vec.Vec token.Token) (pos : Usize) (s : Parser) :
    core.result.Result (Option (Hit (tree.CmpOperator × tree.NodeId))) error.ParseError → Prop
  | .Ok (some hit) => pos.val ≤ hit.«end».val ∧ hit.«end».val ≤ toks.val.length ∧
    hit.value.2.val < s.arena.nodes.val.length
  | .Ok none => True
  | .Err _ => True

def SolidP (toks : alloc.vec.Vec token.Token) :
    core.result.Result (Option (Hit (tree.CmpOperator × tree.NodeId))) error.ParseError → Prop
  | .Ok (some hit) => 0 < hit.«end».val ∧ ∃ h : hit.«end».val - 1 < toks.val.length,
    Spec.isLayoutKind (toks.val[hit.«end».val - 1]).kind = false
  | .Ok none => True
  | .Err _ => True

def AgreesP (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (rule : Spec.Rule) (p fuel : Nat) (nodes : View) :
    core.result.Result (Option (Hit (tree.CmpOperator × tree.NodeId))) error.ParseError → Prop
  | .Ok none => SpecAns st src toks rule p .noMatch
  | .Ok (some hit) => ∃ v, SpecAns st src toks rule p (.matched (.cmp hit.value.1 v) hit.«end».val) ∧
    Means nodes hit.value.2 v
  | .Err (.InvalidSyntax _) => SpecAns st src toks rule p .error
  | .Err (.TooDeep _) => Spec.parseRule (Spec.grammar st) src toks fuel rule p = none
  | .Err .TooLarge => nodes.Big

def PairPost (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (rule : Spec.Rule) (pos : Usize) (fuel : Nat) (s : Parser)
    (r : core.result.Result (Option (Hit (tree.CmpOperator × tree.NodeId))) error.ParseError)
    (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOkP toks pos s' r ∧ SolidP toks r ∧
    IfOk r (MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val) ∧
    AgreesP st (specSrc src) (specToks toks) rule pos.val fuel (viewOf s') r ∧
    IfOk r (MemoSolid toks s'.memo.val)

def PairSpec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (rule : Spec.Rule)
    (f : PairFn) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit rule seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    f src s pos b ⦃ r s' => PairPost st toks src seeds rule pos (b.val / 2) s r s' ⦄

theorem agreesP_fuel_le (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (R : Spec.Rule) (p : Nat)
    (nodes : View) {φ f : Nat} (hf : f ≤ φ)
    (r : core.result.Result (Option (Hit (tree.CmpOperator × tree.NodeId))) error.ParseError)
    (h : AgreesP st src toks R p φ nodes r) : AgreesP st src toks R p f nodes r := by
  match r, h with
  | .Ok none, h => exact h
  | .Ok (some hit), h => exact h
  | .Err (.InvalidSyntax _), h => exact h
  | .Err (.TooDeep _), h => exact parseRule_none_le st src toks hf h
  | .Err .TooLarge, h => exact h

def StepP (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token) : Nat → Nat → Option (Spec.Res Spec.Value) :=
  fun n e => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n [] e .compare_op_bitwise_or_pair

theorem sq_plus_ref_rest (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
    (rest : List (Spec.Peg Spec.Rule)) (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st (specSrc src) (specToks toks) n (.plus (.ref .compare_op_bitwise_or_pair) :: rest) acc q =
      ((Spec.iterate (StepP st src toks n) (toks.val.length + 1) q []).map Spec.plusRes).bind
        (plusKR st (specSrc src) (specToks toks) n rest acc) := by
  have hl : (specToks toks).length = toks.val.length := by simp [specToks]
  simp only [SQ, Spec.execSeq, Spec.exec, hl, Spec.seedFor]
  congr 1
  funext res
  cases res <;> simp [plusKR, SQ, Spec.Peg.isCut]

section
variable (st : Spec.Stubs) (src : Slice U8) (toks : alloc.vec.Vec token.Token)
  (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))

theorem plusP_fail (q e : Nat)
    (h : IterAns (StepP st src toks) toks.val.length [] q (.ok (.list []) e)) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.plus (.ref .compare_op_bitwise_or_pair) :: rest) acc q)
      .fail := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_ref_rest, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusKR]

theorem plusP_ok (q e : Nat) (a : Spec.PTree Spec.Value) (rs : List (Spec.PTree Spec.Value))
    {x : Spec.Res Spec.Value}
    (h : IterAns (StepP st src toks) toks.val.length [] q (.ok (.list (a :: rs)) e))
    (hr : Eventually (fun n => SQ st (specSrc src) (specToks toks) n rest (acc ++ [.list (a :: rs)]) e) x) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.plus (.ref .compare_op_bitwise_or_pair) :: rest) acc q)
      x := by
  obtain ⟨n₀, hn⟩ := h
  obtain ⟨m₀, hm⟩ := hr
  refine ⟨max n₀ m₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_ref_rest, hn n (toks.val.length + 1) (by scalar_tac) (by scalar_tac)]
  simp only [Spec.plusRes, Option.map_some, Option.bind_some, plusKR]
  exact hm n (by scalar_tac)

theorem plusP_error (q : Nat) (h : IterAns (StepP st src toks) toks.val.length [] q .error) :
    Eventually (fun n => SQ st (specSrc src) (specToks toks) n (.plus (.ref .compare_op_bitwise_or_pair) :: rest) acc q)
      .error := by
  obtain ⟨n₀, hn⟩ := h
  refine ⟨n₀, fun n hn' => ?_⟩
  beta_reduce
  rw [sq_plus_ref_rest, hn n (toks.val.length + 1) hn' (by scalar_tac)]
  simp [Spec.plusRes, plusKR]

theorem plusP_none (q f : Nat) (h : IterNone (StepP st src toks) f [] q) :
    SQ st (specSrc src) (specToks toks) f (.plus (.ref .compare_op_bitwise_or_pair) :: rest) acc q = none := by
  rw [sq_plus_ref_rest, h (toks.val.length + 1)]
  rfl

end

inductive CollectsP (vw : View) : List tree.CmpOperator → List tree.NodeId → List (Spec.PTree Spec.Value) → Prop
  | nil : CollectsP vw [] [] []
  | cons {op : tree.CmpOperator} {id : tree.NodeId} {v : Spec.Node} {ops : List tree.CmpOperator}
      {ids : List tree.NodeId} {acc : List (Spec.PTree Spec.Value)} :
      Means vw id v → CollectsP vw ops ids acc → CollectsP vw (op :: ops) (id :: ids) (.val (.cmp op v) :: acc)

theorem CollectsP.grow {vw vw' : View} {ops : List tree.CmpOperator} {ids : List tree.NodeId}
    {acc : List (Spec.PTree Spec.Value)} (h : CollectsP vw ops ids acc) (hs : vw.Sub vw') :
    CollectsP vw' ops ids acc := by
  induction h with
  | nil => exact .nil
  | cons hm _ ih => exact .cons (hm.grow hs) ih

theorem CollectsP.nil_iff {vw : View} {ops : List tree.CmpOperator} {ids : List tree.NodeId}
    {acc : List (Spec.PTree Spec.Value)} (h : CollectsP vw ops ids acc) : ids = [] ↔ acc = [] := by
  cases h <;> simp

theorem CollectsP.ops_eq {vw : View} {ops : List tree.CmpOperator} {ids : List tree.NodeId}
    {acc : List (Spec.PTree Spec.Value)} (h : CollectsP vw ops ids acc) : Spec.cmpOps acc = ops := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [Spec.cmpOps, ih]

theorem CollectsP.append {vw : View} {ops1 ops2 : List tree.CmpOperator} {ids1 ids2 : List tree.NodeId}
    {acc1 acc2 : List (Spec.PTree Spec.Value)} (h1 : CollectsP vw ops1 ids1 acc1)
    (h2 : CollectsP vw ops2 ids2 acc2) : CollectsP vw (ops1 ++ ops2) (ids1 ++ ids2) (acc1 ++ acc2) := by
  induction h1 with
  | nil => exact h2
  | cons hm _ ih => exact .cons hm ih

theorem CollectsP.mapM {vw : View} {ops : List tree.CmpOperator} {ids : List tree.NodeId}
    {acc : List (Spec.PTree Spec.Value)} (h : CollectsP vw ops ids acc) :
    ∃ k, ∀ k', k ≤ k' → ids.mapM (meaning vw k') = some (Spec.cmpExprs acc) := by
  induction h with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons hm _ ih =>
    obtain ⟨k1, hk1⟩ := hm
    obtain ⟨k2, hk2⟩ := ih
    refine ⟨max k1 k2, fun k' hk' => ?_⟩
    have h1 := meaning_le_gen (View.Sub.refl _) k1 k' (by scalar_tac) _ _ hk1
    simp only [List.mapM_cons, h1, hk2 k' (by scalar_tac), Spec.cmpExprs]
    rfl

end seedbed_python.parser
