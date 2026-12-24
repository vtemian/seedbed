import Spec.TypeScript.Grammar
import Spec.TypeScript.Progress

namespace Spec.TypeScript.Initial

def rank : Rule → Nat
  | .file => 9
  | .statement => 8
  | .expression | .concise_body => 7
  | .assignment_expression => 6
  | .conditional_expression => 5
  | .shift => 4
  | .multiplicative => 3
  | .left_hand_side => 2
  | .primary_expression | .arrow_function => 1
  | _ => 0

def strict (r : Rule) : Bool := decide (r ≠ .file)

def ranks : Ranks := ⟨rank, strict, 10, by intro r; cases r <;> decide⟩

theorem grammar_checked (r : Rule) : ranks.checked grammar r = true := by
  cases r <;> decide +kernel

example : guarded ranks grammar false (Form.many (owner := .file) .here) = false := by decide
example : guarded ranks grammar false (Form.look (owner := .type) (.ref .type)) = false := by decide
example : guarded ranks grammar true (Form.ref (owner := .type) .type_assertion) = false := by decide

theorem run_progress {src : Source} {depth : Nat} {r : Rule} {ctx : Context} {p q : Nat}
    {v : Value r} {tr : Derivation} (hs : strict r = true) (hp : p ≤ src.length)
    (h : run grammar src depth r ctx p = .hit v q tr) : p < q ∧ q ≤ src.length :=
  Ranks.run_progress grammar_checked hs hp h

def fuel (src : Source) : Nat := ranks.fuel src

def Finished : Reply Node → Prop
  | .hit .. | .fail (.lexical _) | .fail (.syntaxError _) => True
  | .fail _ => False

theorem fuel_enough (src : Source) (mode : Mode) (depth : Nat) (hd : fuel src ≤ depth) :
    Finished (parse src mode depth) := by
  have hw := Nat.lt_of_lt_of_le (ranks.enough src 0 .file) hd
  have h := Ranks.run_settled (src := src) (ctx := .root mode) grammar_checked (by decide +kernel) (Nat.zero_le _) hw
  rw [parse]
  split
  · trivial
  rw [runFile]
  cases hr : run grammar src depth .file (.root mode) 0 with
  | fail reason =>
    rw [hr] at h
    cases reason <;> exact h
  | hit statements q trace =>
    simp only
    cases scan src q .normal mode with
    | error => trivial
    | ok t =>
      by_cases ht : t.kind = .eof
      · simp [ht, finishFile]
        split <;> trivial
      · simp [ht, Finished]

def parseFile (src : Source) (mode : Mode) : Reply Node :=
  parse src mode (fuel src)

theorem parseFile_finished (src : Source) (mode : Mode) : Finished (parseFile src mode) :=
  fuel_enough src mode _ (Nat.le_refl _)

theorem parse_outcome (src : Source) (mode : Mode) (depth : Nat) :
    parse src mode depth = .fail .exhausted ∨ parse src mode depth = parseFile src mode := by
  by_cases he : parse src mode depth = .fail .exhausted
  · exact .inl he
  right
  rcases Nat.le_total depth (fuel src) with h | h
  · exact (parse_mono h he).symm
  · apply parse_mono h
    intro hbad
    have hf := parseFile_finished src mode
    rw [parseFile, hbad] at hf
    exact hf

theorem parseFile_rebuild {src : Source} {mode : Mode} {tree : Node} {next : Nat}
    {trace : Derivation} (h : parseFile src mode = .hit tree next trace) :
    Spec.TypeScript.rebuild src trace.tokens = src :=
  parse_rebuild h

end Spec.TypeScript.Initial
