import Spec.TypeScript.Full.CheckRegistry
import Spec.TypeScript.Full.FileBodies
import Spec.TypeScript.Grammar
import Spec.TypeScript.Lexical.Bodies

namespace Spec.TypeScript.Full

inductive Phase where
  | lexical | file | check | parser
  deriving DecidableEq

def phaseOf : Initial.ResultKind → Phase
  | .lexical => .lexical
  | .file => .file
  | .check => .check
  | .node | .items | .delimited | .terminator | .access | .chain => .parser

def ParserLabel {Out : Rule → Type} (g : Initial.Grammar Out) {r : Rule} (a : Alternative r) : Prop :=
  ∃ info : Initial.Graph.Info r, Initial.Graph.describe g r = .ok info ∧ a ∈ info.labels

def DefinedIn {r : Rule} (a : Alternative r) : Phase → Prop
  | .lexical => (r, a.val) ∈ lexicalAlternatives
  | .file => (r, a.val) ∈ fileAlternatives
  | .check => (r, a.val) ∈ checkAlternatives
  | .parser => ParserLabel Initial.grammar a ∨ ParserLabel grammar a

def initialOnly : List (Rule × String) :=
  [(.jsx_attribute, "expression"), (.primary_expression, "bigint"),
   (.primary_expression, "integer"), (.primary_expression, "jsx"),
   (.primary_expression, "regex"), (.primary_expression, "string"),
   (.type, "number"), (.type, "reference")]

theorem initialOnly_valid : initialOnly.length = 8 ∧ initialOnly.Nodup ∧
    initialOnly.all (fun p => decide (p.2 ∈ p.1.alts.map Entry.label)) = true := by
  decide +kernel

private def parserAt (r : Rule) : Bool :=
  match Initial.Graph.describe Initial.grammar r, Initial.Graph.describe grammar r with
  | .ok early, .ok full =>
    r.choices.all fun a => decide (
      ((a ∈ early.labels ∨ a ∈ full.labels) ↔ Phase.parser = phaseOf (Initial.resultKind r)) ∧
      ((a ∈ early.labels ∧ a ∉ full.labels) ↔ (r, a.val) ∈ initialOnly))
  | _, _ => false

private theorem parser_registered (r : Rule) : parserAt r = true := by
  cases r <;> decide +kernel

theorem parser_exact (r : Rule) (a : Alternative r) :
    (DefinedIn a .parser ↔ Phase.parser = phaseOf (Initial.resultKind r)) ∧
    ((ParserLabel Initial.grammar a ∧ ¬ ParserLabel grammar a) ↔ (r, a.val) ∈ initialOnly) := by
  have h := parser_registered r
  unfold parserAt at h
  split at h
  next early full hi hf =>
    have ha := of_decide_eq_true (List.all_eq_true.mp h a (Rule.complete r a))
    simpa [DefinedIn, ParserLabel, hi, hf] using ha
  all_goals contradiction

private def covers (p : Phase) (keys : List (Rule × String)) (r : Rule) : Bool :=
  if p = phaseOf (Initial.resultKind r) then
    r.choices.all fun a => decide ((r, a.val) ∈ keys)
  else true

private theorem bodies (r : Rule) :
    (covers .lexical lexicalAlternatives r && covers .file fileAlternatives r) = true := by
  cases r <;> decide +kernel

private theorem registry_exact {p : Phase} {keys : List (Rule × String)} {r : Rule}
    (a : Alternative r) (complete : covers p keys r = true)
    (aligned : keys.all (fun k => decide (p = phaseOf (Initial.resultKind k.1))) = true) :
    (r, a.val) ∈ keys ↔ p = phaseOf (Initial.resultKind r) := by
  constructor
  · intro h
    exact of_decide_eq_true (List.all_eq_true.mp aligned _ h)
  · intro h
    rw [covers, ite_eq_left h] at complete
    exact of_decide_eq_true (List.all_eq_true.mp complete a (Rule.complete r a))

theorem phase_exact (r : Rule) (a : Alternative r) (p : Phase) :
    DefinedIn a p ↔ p = phaseOf (Initial.resultKind r) := by
  obtain ⟨hl, hf⟩ := Bool.and_eq_true_iff.mp (bodies r)
  cases p with
  | lexical => exact registry_exact a hl (by decide +kernel)
  | file => exact registry_exact a hf (by decide +kernel)
  | check =>
    rw [DefinedIn, checkAlternatives_exact]
    cases Initial.resultKind r <;> decide
  | parser => exact (parser_exact r a).1

theorem phase_unique (r : Rule) (a : Alternative r) :
    ∃ p, DefinedIn a p ∧ ∀ q, DefinedIn a q → q = p :=
  ⟨phaseOf (Initial.resultKind r), (phase_exact r a _).mpr rfl, fun p => (phase_exact r a p).mp⟩

end Spec.TypeScript.Full
