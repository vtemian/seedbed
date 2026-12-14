import Proofs.Parser.StarNamedExpressions
import Proofs.Parser.LoopTryBase
import Proofs.Parser.Raise
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def withItemC : Spec.Peg Spec.Rule := .choice [.tok .Comma, .tok .Rpar, .tok .Colon]

def withItemR1 : List (Spec.Peg Spec.Rule) := [.tok .KwAs, .ref .star_target, .ahead withItemC]

def withItemAlt0 : Spec.Peg Spec.Rule := .seq (.ref .expression :: withItemR1)

def withItemAlt1 : Spec.Peg Spec.Rule := .seq [.ref .expression]

theorem with_item_body (st : Spec.Stubs) : (Spec.grammar st).body .with_item =
    .choice ([withItemAlt0] ++ [withItemAlt1]) := rfl

theorem with_item_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .with_item = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem with_item_actions (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q a : Nat)
    (e t : Spec.Node) :
    (Spec.grammar st).action src toks .with_item p q
      (.alt 0 (.seq [.val (.node e), .tok a, .val (.node t), .empty])) =
        .node (.withItem e (some t) (Spec.extra toks p q)) ∧
    (Spec.grammar st).action src toks .with_item p q (.alt 1 (.seq [.val (.node e)])) =
        .node (.withItem e none (Spec.extra toks p q)) := by
  constructor <;>
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.withItemAction]

theorem with_item_means (l : View) (id c : tree.NodeId) (o : Option tree.NodeId)
    (cv : Spec.Node) (ov : Option Spec.Node) (range : text.TextRange) (k : Nat)
    (hid : id.val = l.nodes.length) (h1 : meaning l k c = some cv)
    (h2 : o.mapM (meaning l k) = some ov) :
    Means (l.push ⟨.WithItem ⟨c, o⟩, range⟩) id (.withItem cv ov (specSpan range)) := by
  refine ⟨k + 1, ?_⟩
  have hsub := View.Sub.push l ⟨.WithItem ⟨c, o⟩, range⟩
  have h1' : meaning ⟨l.nodes ++ [⟨.WithItem ⟨c, o⟩, range⟩], l.lists, l.ops, l.olists, l.ids⟩ k c = some cv :=
    meaning_le hsub k c cv h1
  have h2' : o.mapM (meaning ⟨l.nodes ++ [⟨.WithItem ⟨c, o⟩, range⟩], l.lists, l.ops, l.olists, l.ids⟩ k) = some ov :=
    optionMapM_le (fun a => meaning_le hsub k a) o ov h2
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, h1', h2']
  rfl

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

def wiK (n : Nat) : Spec.Res Spec.Value → Option (Spec.Res Spec.Value) := fun res =>
  (kont st src toks n withItemR1 [] res).bind (chooseNext 0
    ((kont st src toks n [] [] res).bind (chooseNext 1 (some .fail))))

theorem wi_chain (p n : Nat) :
    chainTo [cx st src toks p n withItemAlt0] 0 (cx st src toks p n withItemAlt1) =
      (Spec.run (Spec.grammar st) src toks n [] p .expression).bind (wiK st src toks n) := by
  simp only [chainTo, withItemAlt0, withItemAlt1, cx_seq, withItemR1, SQ_ref]
  cases hE : Spec.run (Spec.grammar st) src toks n [] p .expression with
  | none => rfl
  | some res => rfl

theorem SQ_ahead_c (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat) :
    SQ st src toks n [.ahead withItemC] acc q =
      if Spec.kindAt toks q = some .Comma ∨ Spec.kindAt toks q = some .Rpar ∨
          Spec.kindAt toks q = some .Colon
      then some (.ok (.seq (acc ++ [.empty])) q) else some .fail := by
  by_cases h1 : Spec.kindAt toks q = some .Comma
  · simp [SQ, withItemC, Spec.execSeq, Spec.exec, Spec.execChoice, Spec.aheadRes, h1]
  · by_cases h2 : Spec.kindAt toks q = some .Rpar
    · simp [SQ, withItemC, Spec.execSeq, Spec.exec, Spec.execChoice, Spec.aheadRes, h2]
    · by_cases h3 : Spec.kindAt toks q = some .Colon
      · simp [SQ, withItemC, Spec.execSeq, Spec.exec, Spec.execChoice, Spec.aheadRes, h3]
      · simp [SQ, withItemC, Spec.execSeq, Spec.exec, Spec.execChoice, Spec.aheadRes, h1, h2, h3]

end

end seedbed_python.parser
