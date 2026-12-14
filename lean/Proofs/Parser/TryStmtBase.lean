import Proofs.Parser.ForStmtBase
import Proofs.Parser.ExceptStarBlock
import Proofs.Parser.ExceptBlock
import Proofs.Parser.FinallyBlock
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def tryHeadItems (rest : List (Spec.Peg Spec.Rule)) : List (Spec.Peg Spec.Rule) :=
  .tok .KwTry :: .forced .Colon :: .ref .block :: rest

def tryTailItems : List (Spec.Peg Spec.Rule) := [.opt (.ref .else_block), .opt (.ref .finally_block)]

def tryAlt0 : Spec.Peg Spec.Rule := .seq (tryHeadItems [.ref .finally_block])

def tryAltN (N : Spec.Rule) : Spec.Peg Spec.Rule := .seq (tryHeadItems (.plus (.ref N) :: tryTailItems))

def tryIdx : Bool → Nat
  | false => 1
  | true => 2

def tryRule : Bool → Spec.Rule
  | false => .except_block
  | true => .except_star_block

def optT : Option (List Spec.Node) → Spec.PTree Spec.Value
  | none => .opt none
  | some os => .opt (some (.val (.nodes os)))

def tryNode : Bool → List Spec.Node → List Spec.Node → List Spec.Node → List Spec.Node → Spec.Span →
    Spec.Node
  | false, b, h, o, f, sp => .tryStmt b h o f sp
  | true, b, h, o, f, sp => .tryStarStmt b h o f sp

def tryStmtOf : Bool → tree.NodeList → tree.NodeList → tree.NodeList → tree.NodeList → tree.Stmt
  | false, b, h, o, f => .Try b h o f
  | true, b, h, o, f => .TryStar b h o f

theorem try_body (st : Spec.Stubs) : (Spec.grammar st).body .try_stmt =
    .choice ([tryAlt0, tryAltN .except_block] ++ [tryAltN .except_star_block]) := rfl

theorem try_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .try_stmt = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem try_actions0 (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (a b : Nat)
    (bs fs : List Spec.Node) (p e : Nat) :
    (Spec.grammar st).action src toks .try_stmt p e
      (.alt 0 (.seq [.tok a, .tok b, .val (.nodes bs), .val (.nodes fs)])) =
      .node (.tryStmt bs [] [] fs (Spec.extra toks p e)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.tryStmtAction]

theorem try_actionsN (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (star : Bool) (a b : Nat)
    (bs : List Spec.Node) (items : List (Spec.PTree Spec.Value)) (oo fo : Option (List Spec.Node))
    (p e : Nat) :
    (Spec.grammar st).action src toks .try_stmt p e
      (.alt (tryIdx star) (.seq [.tok a, .tok b, .val (.nodes bs), .list items, optT oo, optT fo])) =
      .node (tryNode star bs (Spec.nodesOf items) (oo.getD []) (fo.getD []) (Spec.extra toks p e)) := by
  cases star <;> cases oo <;> cases fo <;>
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.tryStmtAction,
    Spec.orelseOf, optT, tryNode, tryIdx]

theorem try_means (star : Bool) (l : View) (id : tree.NodeId) (bl hl ol fl : tree.NodeList)
    (range : text.TextRange) (bs hs os fs : List Spec.Node) (bids hids oids fids : List tree.NodeId)
    (k : Nat) (hid : id.val = l.nodes.length)
    (hsb : slice l.lists bl.start.val bl.len.val = some bids) (hb : bids.mapM (meaning l k) = some bs)
    (hsh : slice l.lists hl.start.val hl.len.val = some hids) (hh : hids.mapM (meaning l k) = some hs)
    (hso : slice l.lists ol.start.val ol.len.val = some oids) (ho : oids.mapM (meaning l k) = some os)
    (hsf : slice l.lists fl.start.val fl.len.val = some fids) (hf : fids.mapM (meaning l k) = some fs) :
    Means (l.push ⟨.Stmt (tryStmtOf star bl hl ol fl), range⟩) id
      (tryNode star bs hs os fs (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hsub := View.Sub.push l ⟨.Stmt (tryStmtOf star bl hl ol fl), range⟩
  have hb' := listMapM_le (fun a => meaning_le hsub k a) bids bs hb
  have hh' := listMapM_le (fun a => meaning_le hsub k a) hids hs hh
  have ho' := listMapM_le (fun a => meaning_le hsub k a) oids os ho
  have hf' := listMapM_le (fun a => meaning_le hsub k a) fids fs hf
  cases star <;>
  · simp only [View.push, tryStmtOf] at hb' hh' ho' hf'
    rw [meaning]
    simp only [tryStmtOf, tryNode, View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, hsb, hsh, hso, hsf, Option.bind_some, hb', hh', ho', hf']
    rfl

end seedbed_python.parser
