import SeedbedTypeScript.Types
import Spec.TypeScript.Full.Grammar

namespace seedbed_typescript.parser.rule

open Spec.TypeScript.Initial (ResultKind resultKind)
open Spec.TypeScript.Full (grammar)

def dispatchKind : Rule → ResultKind
  | .Node _ => .node
  | .Items _ => .items
  | .Delimited _ => .delimited
  | .Terminator _ => .terminator
  | .Access _ => .access
  | .Chain _ => .chain

open Lean in
private def dispatchGroups : List (ResultKind × Name × Name) :=
  [(.node, ``Rule.Node, ``NodeRule), (.items, ``Rule.Items, ``ItemsRule),
   (.delimited, ``Rule.Delimited, ``DelimitedRule),
   (.terminator, ``Rule.Terminator, ``TerminatorRule),
   (.access, ``Rule.Access, ``AccessRule), (.chain, ``Rule.Chain, ``ChainRule)]

open Lean in
private def groupRows (kind : ResultKind) (typeName : Name) :
    Elab.Tactic.TacticM (List (Spec.TypeScript.Rule × Name)) := do
  let rust ← getConstInfoInduct typeName
  let ids := (Spec.TypeScript.allRules.filter fun r => resultKind r == kind).mergeSort
    (fun a b => decide (a.name ≤ b.name))
  let names := ids.map fun r => String.join ((r.name.splitOn "_").map String.capitalize)
  unless rust.ctors.map (·.getString!) == names do
    throwError "{typeName} constructors must follow the sorted specification names"
  return ids.zip rust.ctors

open Lean in
private def enumCases (typeName : Name) (target : Expr) (arms : Array Expr) : Expr :=
  let domain := mkConst typeName
  let motive := mkLambda `_ BinderInfo.default domain target
  let cases := mkApp2 (mkConst (.str typeName "casesOn") [1]) motive (mkBVar 0)
  mkLambda `r BinderInfo.default domain (mkAppN cases arms)

open Lean in
def decode : Rule → Spec.TypeScript.Rule := by
  run_tac
    let target := mkConst ``Spec.TypeScript.Rule
    let mut arms := #[]
    for (kind, _, inner) in dispatchGroups do
      let rows ← groupRows kind inner
      let ids := rows.toArray.map fun row => mkConst (.str ``Spec.TypeScript.Rule row.1.name)
      arms := arms.push (enumCases inner target ids)
    Elab.Tactic.closeMainGoal `decode (enumCases ``Rule target arms)

open Lean in
def encode : Spec.TypeScript.Rule → Option Rule := by
  run_tac
    let spec ← getConstInfoInduct ``Spec.TypeScript.Rule
    let rust := mkConst ``Rule
    let target := mkApp (mkConst ``Option [0]) rust
    let absent := mkApp (mkConst ``Option.none [0]) rust
    let mut arms := Array.replicate spec.ctors.length absent
    for (kind, outer, inner) in dispatchGroups do
      let rows ← groupRows kind inner
      for (r, ctor) in rows do
        let value := mkApp (mkConst outer) (mkConst ctor)
        arms := arms.set! r.ctorIdx (mkApp2 (mkConst ``Option.some [0]) rust value)
    Elab.Tactic.closeMainGoal `encode (enumCases spec.name target arms)

theorem decode_result (d : Rule) : resultKind (decode d) = dispatchKind d := by
  cases d <;> rename_i x <;> cases x <;> rfl

theorem encode_decode (d : Rule) : encode (decode d) = some d := by
  cases d <;> rename_i x <;> cases x <;> rfl

theorem decode_injective : Function.Injective decode := by
  intro a b h
  have eq := congrArg encode h
  rw [encode_decode, encode_decode] at eq
  exact Option.some.inj eq

theorem encode_available (r : Spec.TypeScript.Rule) :
    (encode r).isSome = (grammar r).isSome := by
  cases r <;> rfl

private theorem decode_map (r : Spec.TypeScript.Rule) :
    (encode r).map decode = (encode r).map (fun _ => r) := by
  cases r <;> rfl

theorem encode_iff (r : Spec.TypeScript.Rule) (d : Rule) :
    encode r = some d ↔ decode d = r := by
  constructor
  · intro h
    have eq := decode_map r
    rw [h] at eq
    exact Option.some.inj eq
  · rintro rfl
    exact encode_decode d

theorem decode_exact (r : Spec.TypeScript.Rule) (kind : ResultKind) :
    (grammar r).isSome = true ∧ resultKind r = kind ↔
      ∃ d, decode d = r ∧ dispatchKind d = kind ∧ ∀ e, decode e = r → e = d := by
  rw [← encode_available, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨d, hd⟩, hk⟩
    have he := (encode_iff r d).mp hd
    refine ⟨d, he, ?_, fun e h => decode_injective (h.trans he.symm)⟩
    rw [← decode_result, he, hk]
  · rintro ⟨d, rfl, hk, _⟩
    exact ⟨⟨d, encode_decode d⟩, (decode_result d).trans hk⟩

end seedbed_typescript.parser.rule
