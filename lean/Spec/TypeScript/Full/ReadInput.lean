import Spec.TypeScript.Full.ReadRun

namespace Spec.TypeScript.Full.Read

open Initial

abbrev probe (src : Input) (pos : Nat) (mode : Mode) : Nat :=
  Doc.Reader.probe ⟨mode, src.entry⟩ src.bytes pos

abbrev scan (src : Input) (pos : Nat) (goal : Goal) (mode : Mode) : ScanResult :=
  Doc.Reader.scan ⟨mode, src.entry⟩ src.bytes pos goal

abbrev eval {Out} {owner : Rule} (src : Input) (call : Call Out) (ctx : Context) (pos : Nat)
    {α : Type} (a : Form Out owner α) : Reply α :=
  Doc.eval src.entry src.bytes call ctx pos a

theorem probe_none (src : Source) (pos : Nat) (mode : Mode) :
    probe ⟨src, none, .typescript⟩ pos mode = pos := rfl

theorem scan_none (src : Source) (pos : Nat) (goal : Goal) (mode : Mode) :
    scan ⟨src, none, .typescript⟩ pos goal mode = Initial.scan src pos goal mode :=
  Doc.scan_plain src pos goal mode

theorem eval_none {Out} {owner : Rule} {α : Type} (src : Source)
    (call : Call Out) (ctx : Context) (pos : Nat) (a : Form Out owner α) :
    eval ⟨src, none, .typescript⟩ call ctx pos a = Initial.eval src call ctx pos a :=
  Doc.eval_plain src call ctx pos a

end Spec.TypeScript.Full.Read
