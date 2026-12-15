import Proofs.Parser.StarAtomParen
import Proofs.Parser.PatternClosed
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def StopAt (toks : List Spec.Tok) (q : Nat) : Prop :=
  Spec.kindAt toks q = some .Dot ∨ Spec.kindAt toks q = some .Lpar ∨ Spec.kindAt toks q = some .Equal

instance (toks : List Spec.Tok) (q : Nat) : Decidable (StopAt toks q) := by
  unfold StopAt
  infer_instance

def stopPeg : Spec.Peg Spec.Rule := .notAhead (.choice [.tok .Dot, .tok .Lpar, .tok .Equal])

def ptAlt : Spec.Peg Spec.Rule :=
  .seq [.notAhead (.soft (Spec.Body.word "_")), .tok .Name, stopPeg]

def wildAlt : Spec.Peg Spec.Rule := .seq [.soft (Spec.Body.word "_"), .notAhead (.tok .Equal)]

def valueAlt : Spec.Peg Spec.Rule := .seq [.ref .attr, stopPeg]

theorem exec_stop {V : Type} (src : List Nat) (toks : List Spec.Tok)
    (call : Nat → Spec.Rule → Option (Spec.Res V)) (seeds : Spec.Seeds Spec.Rule V) (q : Nat) :
    Spec.exec src toks call seeds stopPeg q = some (if StopAt toks q then .fail else .ok .empty q) := by
  unfold stopPeg StopAt
  by_cases h1 : Spec.kindAt toks q = some .Dot
  · simp [Spec.exec, Spec.execChoice, h1, Spec.notAheadRes]
  by_cases h2 : Spec.kindAt toks q = some .Lpar
  · simp [Spec.exec, Spec.execChoice, h2, Spec.notAheadRes]
  by_cases h3 : Spec.kindAt toks q = some .Equal
  · simp [Spec.exec, Spec.execChoice, h3, Spec.notAheadRes]
  · simp [Spec.exec, Spec.execChoice, h1, h2, h3, Spec.notAheadRes]

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem cx_pt (p n : Nat) : cx st src toks p n ptAlt =
    if Spec.softAt src toks p (Spec.Body.word "_") = true then some .fail
    else if Spec.kindAt toks p = some .Name then
      (if StopAt toks (p + 1) then some .fail else some (.ok (.seq [.empty, .tok p, .empty]) (p + 1)))
    else some .fail := by
  by_cases h1 : Spec.softAt src toks p (Spec.Body.word "_") = true
  · simp [cx, ptAlt, Spec.exec, Spec.execSeq, h1, Spec.notAheadRes]
  · by_cases h2 : Spec.kindAt toks p = some .Name
    · by_cases h3 : StopAt toks (p + 1)
      · simp [cx, ptAlt, Spec.exec, Spec.execSeq, h1, h2, h3, exec_stop, Spec.notAheadRes, Spec.Peg.isCut]
      · simp [cx, ptAlt, Spec.exec, Spec.execSeq, h1, h2, h3, exec_stop, Spec.notAheadRes, Spec.Peg.isCut]
    · simp [cx, ptAlt, Spec.exec, Spec.execSeq, h1, h2, Spec.notAheadRes, Spec.Peg.isCut]

theorem cx_wild (p n : Nat) : cx st src toks p n wildAlt =
    if Spec.softAt src toks p (Spec.Body.word "_") = true then
      (if Spec.kindAt toks (p + 1) = some .Equal then some .fail
        else some (.ok (.seq [.tok p, .empty]) (p + 1)))
    else some .fail := by
  by_cases h1 : Spec.softAt src toks p (Spec.Body.word "_") = true
  · by_cases h2 : Spec.kindAt toks (p + 1) = some .Equal
    · simp [cx, wildAlt, Spec.exec, Spec.execSeq, h1, h2, Spec.notAheadRes, Spec.Peg.isCut]
    · simp [cx, wildAlt, Spec.exec, Spec.execSeq, h1, h2, Spec.notAheadRes, Spec.Peg.isCut]
  · simp [cx, wildAlt, Spec.exec, Spec.execSeq, h1, Spec.Peg.isCut]

end

end seedbed_python.parser
