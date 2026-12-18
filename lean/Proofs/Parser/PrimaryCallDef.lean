import Proofs.Parser.PrimarySub
import Proofs.Parser.CachedArgument
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

abbrev ArgsFn := Slice U8 → Parser → Usize → Usize →
  Result (core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId × alloc.vec.Vec tree.NodeId)))
    error.ParseError × Parser)

def HitOkA (toks : alloc.vec.Vec token.Token) (pos : Usize) (s : Parser) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId × alloc.vec.Vec tree.NodeId)))
      error.ParseError → Prop
  | .Ok (some hit) => pos.val ≤ hit.«end».val ∧ hit.«end».val ≤ toks.val.length ∧
    (∀ id ∈ hit.value.1.val, id.val < s.arena.nodes.val.length) ∧
    (∀ id ∈ hit.value.2.val, id.val < s.arena.nodes.val.length)
  | .Ok none => True
  | .Err _ => True

def SolidA (toks : alloc.vec.Vec token.Token) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId × alloc.vec.Vec tree.NodeId)))
      error.ParseError → Prop
  | .Ok (some hit) => 0 < hit.«end».val ∧ ∃ h : hit.«end».val - 1 < toks.val.length,
    Spec.isLayoutKind (toks.val[hit.«end».val - 1]).kind = false
  | .Ok none => True
  | .Err _ => True

def AgreesA (src : List Nat) (toks : List Spec.Tok)
    (rule : Spec.Rule) (p fuel : Nat) (nodes : View) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId × alloc.vec.Vec tree.NodeId)))
      error.ParseError → Prop
  | .Ok none => SpecAns src toks rule p .noMatch
  | .Ok (some hit) => ∃ xs ks, SpecAns src toks rule p (.matched (.args xs ks) hit.«end».val) ∧
    MeansAll nodes hit.value.1.val xs ∧ MeansAll nodes hit.value.2.val ks
  | .Err (.InvalidSyntax _) => SpecAns src toks rule p .error
  | .Err (.TooDeep _) => Spec.parseRule Spec.pythonGrammar src toks fuel rule p = none
  | .Err .TooLarge => nodes.Big

def ArgsPost (toks : alloc.vec.Vec token.Token) (src : Slice U8) (seeds : Seeds)
    (rule : Spec.Rule) (pos : Usize) (fuel : Nat) (s : Parser)
    (r : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId × alloc.vec.Vec tree.NodeId)))
      error.ParseError) (s' : Parser) : Prop :=
  Good toks s' ∧ Grow s s' ∧ HitOkA toks pos s' r ∧ SolidA toks r ∧
    IfOk r (MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s') s'.memo.val) ∧
    AgreesA (specSrc src) (specToks toks) rule pos.val fuel (viewOf s') r ∧
    IfOk r (MemoSolid toks s'.memo.val)

def ArgsSpec (toks : alloc.vec.Vec token.Token) (src : Slice U8) (rule : Spec.Rule)
    (f : ArgsFn) (b : Usize) : Prop :=
  ∀ seeds s pos, EndsEof toks → SeedsFit rule seeds pos.val → Good toks s →
    pos.val < toks.val.length → s.memo.val.length = toks.val.length →
    MemoCorrect (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    f src s pos b ⦃ r s' => ArgsPost toks src seeds rule pos (b.val / 2) s r s' ⦄

def callRest (func : Hit tree.NodeId) (pos : Usize) (args kws : alloc.vec.Vec tree.NodeId)
    (after : Usize) (state2 : Parser) :
    Result (core.result.Result (Option (Hit tree.NodeId)) error.ParseError × Parser) := do
  let b1 ← parser.«at» state2 after token.TokenKind.Rpar
  if b1
  then
    addTwo (alloc.vec.Vec.deref args) (alloc.vec.Vec.deref kws)
      (fun val2 val3 state4 => do
        let i1 ← after + 1#usize
        parser.action.finish state4 (tree.NodeKind.Expr (tree.Expr.Call func.value val2 val3)) pos i1)
      state2
  else
    let r2 ← parser.no_match tree.NodeId
    ok (r2, state2)

def callTail : Hit tree.NodeId → RuleFn := fun func src s1 pos x => do
  let b ← parser.«at» s1 func.«end» token.TokenKind.Lpar
  if b
  then
    let i ← func.«end» + 1#usize
    let (r1, state2) ← expression.parse_arguments src s1 i x
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (args, keywords, after) ←
        match val1 with
        | none => ok (alloc.vec.Vec.new tree.NodeId, alloc.vec.Vec.new tree.NodeId, i)
        | some hit =>
          let (v, v1) := hit.value
          ok (v, v1, hit.«end»)
      callRest func pos args keywords after state2
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (Hit tree.NodeId)) (core.convert.FromSame error.ParseError) residual
      ok (r2, state2)
  else
    let r1 ← parser.no_match tree.NodeId
    ok (r1, s1)

theorem call_eq : expression.call = seedThen .Primary callTail := by
  funext src s pos x
  unfold expression.call seedThen
  rw [parse_primary_eq]
  congr 1
  funext ⟨r, s1⟩
  rcases r with (_ | func) | err
  · simp [core.result.Result.Insts.CoreOpsTry.branch]
  · simp [core.result.Result.Insts.CoreOpsTry.branch, callTail]
    congr 1
    funext b
    cases b
    · rfl
    simp only [↓reduceIte]
    congr 1
    funext i
    obtain ⟨v, hv, h⟩ := cached_probe s1 i x
    cases v with
    | none =>
      simp only [hv, bind_ok]
      rfl
    | some hit =>
      obtain ⟨hb, hop, hc⟩ := h hit rfl
      have ha := cached_args src s1 i x hit hb hop hc.rpar (fun y => cached_item src s1 i y hit hc)
      simp [hv, ha, lift, callRest, hc.rpar]
      rfl
  simp [core.result.Result.Insts.CoreOpsTry.branch]

theorem primary_raw_eq : expression.primary_raw = orElse (seedThen .Primary attrTail)
    (orElse (seedThen .Primary genTail) (orElse (seedThen .Primary callTail)
      (orElse (seedThen .Primary subTail) expression.parse_atom))) := by
  funext src s pos x
  unfold expression.primary_raw orElse
  rw [attribute_eq, call_with_generator_eq, call_eq, subscript_eq]
  rfl

theorem primary_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .Primary = expression.primary_raw src s pos x := by
  unfold memo_dispatch
  rfl

end seedbed_python.parser
