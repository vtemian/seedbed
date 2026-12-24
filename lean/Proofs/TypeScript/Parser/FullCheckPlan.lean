import Proofs.TypeScript.Parser.FullCheckRootSlots
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

inductive Plan (src : Source) (x : SourceFile) : List Field → List Cell → Prop
  | nil : Plan src x [] []
  | cons {r : Role} {key : String} {value : Value} {v : Payload} {fs cs}
      (slot : RoleRel r key) (data : DataRel src x value v) (tail : Plan src x fs cs) :
      Plan src x (⟨r, value⟩ :: fs) (⟨key, v⟩ :: cs)

variable {src : Source} {x : SourceFile}

theorem Plan.index {fs : List Field} {cs : List Cell} (valid : Plan src x fs cs)
    (i : Nat) : Read src x fs[i]? cs[i]? := by
  induction valid generalizing i with
  | nil =>
    rw [List.getElem?_nil, List.getElem?_nil]
    exact .endOfSlots
  | cons role data _ ih =>
    cases i with
    | zero => exact .cell role data
    | succ i => exact ih i

def BySlot (f : Usize → Result (Option Field)) (fs : List Field) : Prop :=
  ∀ k : Usize, f k = ok fs[k.val]?

theorem Plan.read {fs : List Field} {cs : List Cell} {f : Usize → Result (Option Field)}
    (valid : Plan src x fs cs) (rows : BySlot f fs) (k : Usize) :
    f k ⦃ r => Read src x r cs[k.val]? ⦄ := by
  rw [rows k, WP.spec_ok]
  exact valid.index _

end seedbed_typescript.parser.full.check_view
