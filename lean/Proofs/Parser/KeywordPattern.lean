import Proofs.Parser.KeyValuePattern
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def kwpBody : PairFnT KvT := fun source state pos val => do
  let b ← parser.«at» state pos token.TokenKind.Name
  if b
  then
    let i ← pos + 1#usize
    let b1 ← parser.«at» state i token.TokenKind.Equal
    if b1
    then
      let i1 ← pos + 2#usize
      let (r1, state1) ← pattern.parse_pattern source state i1 val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | none =>
          let r2 ← no_match KvT
          ok (r2, state1)
        | some value =>
          let (r2, state2) ← action.add_name state1 tree.ExprContext.Load pos
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let r3 ← matched (some val2, value.value) value.«end»
            ok (r3, state2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                (Option (Hit KvT)) (core.convert.FromSame error.ParseError) residual
            ok (r3, state2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (Hit KvT)) (core.convert.FromSame error.ParseError) residual
        ok (r2, state1)
    else
      let r1 ← no_match KvT
      ok (r1, state)
  else
    let r1 ← no_match KvT
    ok (r1, state)

theorem parse_keyword_pattern_eq : pattern.parse_keyword_pattern = viaDescendG kwpBody := by
  funext src s pos x
  unfold pattern.parse_keyword_pattern viaDescendG kwpBody
  rfl

def kwpAlt : Spec.Peg Spec.Rule := .seq [.tok .Name, .tok .Equal, .ref .pattern]

theorem kwp_body (st : Spec.Stubs) :
    (Spec.grammar st).body .keyword_pattern = .choice ([] ++ [kwpAlt]) := rfl

theorem kwp_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .keyword_pattern = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem kwpActionHolds (st : Spec.Stubs) (toks : List Spec.Tok) (p q i c : Nat) (b : Spec.Node) :
    (Spec.grammar st).action src toks .keyword_pattern p q
      (.alt 0 (.seq [.tok i, .tok c, .val (.node b)])) =
      .pair (some (.name .Load (Spec.tokSpan toks i))) b := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.keywordPatternAction]

theorem kwp_chain (st : Spec.Stubs) (toks : List Spec.Tok) (src : List Nat) (p : Nat)
    (h1 : Spec.kindAt toks p = some .Name) (h2 : Spec.kindAt toks (p + 1) = some .Equal) :
    (fun n => cx st src toks p n kwpAlt) = fun n =>
      (Spec.run (Spec.grammar st) src toks n [] (p + 1 + 1) .pattern).bind
        (kont st src toks n [] ([] ++ [.tok p] ++ [.tok (p + 1)])) := by
  funext n
  show SQ st _ _ n _ [] p = _
  rw [SQ_tok]
  simp only [h1, ↓reduceIte]
  rw [SQ_tok]
  simp only [h2, ↓reduceIte]
  rw [SQ_ref]

end seedbed_python.parser
