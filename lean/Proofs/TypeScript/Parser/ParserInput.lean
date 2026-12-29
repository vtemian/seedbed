import Proofs.TypeScript.View
import Spec.TypeScript.Full.ReadInput
open Aeneas Aeneas.Std

namespace seedbed_typescript.parser.reader

open Spec.TypeScript

def Input.spec (src : Input) : Full.Read.Input :=
  ⟨specSource src.src, src.entry.map (·.val), .typescript⟩

theorem Input.length_bound (src : Input) : src.spec.length ≤ Usize.max := by
  simp [Input.spec, Full.Read.Input.length, specSource]

theorem Input.run_plain {Out} (g : Initial.Grammar Out) (src : Slice U8) {a : Option Ahead}
    {js : Option full.javascript.SourceType} (depth : Nat) :
    Full.Read.run g (Input.mk src none a js).spec depth = Initial.run g (specSource src) depth :=
  Full.Read.run_none g (specSource src) depth

theorem Input.scan_plain (src : Slice U8) {a : Option Ahead} {js : Option full.javascript.SourceType}
    (pos : Nat) (goal : Goal) (mode : Mode) :
    Full.Read.scan (Input.mk src none a js).spec pos goal mode =
      Initial.scan (specSource src) pos goal mode :=
  Full.Read.scan_none (specSource src) pos goal mode

theorem Input.eval_plain {Out} {owner : Rule} {α : Type} (src : Slice U8) {ahead : Option Ahead}
    {js : Option full.javascript.SourceType} (call : Initial.Call Out) (ctx : Initial.Context) (pos : Nat)
    (a : Initial.Form Out owner α) :
    Full.Read.eval (Input.mk src none ahead js).spec call ctx pos a =
      Initial.eval (specSource src) call ctx pos a :=
  Full.Read.eval_none (specSource src) call ctx pos a

end seedbed_typescript.parser.reader
