import Proofs.TypeScript.Parser.FullRecord
import Spec.TypeScript.Full.JumpRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jump

open Spec.TypeScript

def jumpKind (k : token.TokenKind) (id : Option full.NodeId) : full.Kind :=
  if specTokenKind k = .kwBreak then .BreakStatement id
  else if specTokenKind k = .kwContinue then .ContinueStatement id
  else .DebuggerStatement

theorem push_jump_spec {src : Source} {s t : full.Parser} {ctx : Initial.Context}
    {k : token.TokenKind} {id : Option full.NodeId} {label : Option Full.Node}
    {start stop : Usize} {tr : Initial.Derivation}
    (ext : full.Extends s t) (h32 : U32.max < Usize.max)
    (bounds : start.val ≤ stop.val ∧ stop.val ≤ src.length)
    (resolved : full.resolveOptional (full.decode src t.nodes.val) id = some label)
    (tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens) :
    full.Parser.push t ⟨⟨start, stop⟩, full.project ctx, jumpKind k id⟩ ⦃ r out =>
      full.NodePost src s r out
        (.hit (Full.jumpNode ⟨start.val, stop.val⟩ (.ofContext ctx) (specTokenKind k) label) stop.val tr) ⦄ := by
  refine full.push_node_spec ext h32 ?_ ?_ tokens
  · rw [full.decodeNode, ite_eq_left bounds]
    simp only [jumpKind, Full.jumpNode]
    by_cases hb : specTokenKind k = .kwBreak
    · simp only [ite_eq_left hb, resolved] <;> rfl
    simp only [ite_eq_right hb]
    by_cases hc : specTokenKind k = .kwContinue
    · simp only [ite_eq_left hc, resolved] <;> rfl
    · simp only [ite_eq_right hc] <;> rfl
  · unfold Full.jumpNode
    split
    · rfl
    split <;> rfl

end seedbed_typescript.parser.jump
