import Proofs.TypeScript.Parser.ParserLogical
import Spec.TypeScript.Full.ReadValidity
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.reader

open Spec.TypeScript

theorem Input.spec_bytes (src : Input) : src.spec.bytes = specSource src.src := rfl

theorem Input.spec_length (src : Input) :
    src.spec.length = (specSource src.src).length := rfl

theorem Input.spec_entry (src : Input) :
    src.spec.entry = src.entry.map (·.val) := rfl

theorem scan_doc_spec (src : Input) [src.Fresh] (pos : Usize) (goal : token.Goal) (mode : token.Mode) :
    scan src pos goal mode ⦃ out => specScan out =
      Initial.Doc.Reader.scan ⟨specMode mode, src.spec.entry⟩ src.spec.bytes pos.val
        (specGoal goal) ⦄ :=
  scan_spec src pos goal mode

theorem scan_valid {src : Source} {pos : Nat} {goal : Goal} {t : Token}
    {d : Initial.Doc.Reader} (h : d.scan src pos goal = .ok t) :
    Full.Read.ValidAt src.length pos t ∧ t.goal = goal ∧
      (t.kind ≠ .eof → pos < t.span.stop) :=
  Full.Read.scan_valid (src := ⟨src, d.entry, .typescript⟩) (mode := d.mode) h

theorem scan_progress {src : Source} {pos : Nat} {goal : Goal} {t : Token}
    {d : Initial.Doc.Reader} (h : d.scan src pos goal = .ok t) (hn : t.kind ≠ .eof) :
    pos < t.span.stop ∧ t.span.stop ≤ src.length :=
  ⟨(scan_valid h).2.2 hn, (scan_valid h).1.1.bounds.2⟩

theorem scan_past {src : Source} {pos : Nat} {goal : Goal} {d : Initial.Doc.Reader}
    (past : src.length < pos) :
    d.scan src pos goal = .error ⟨.invalidPosition, pos⟩ := by
  have empty : d.star src pos = none := by
    cases he : d.entry <;> simp [Initial.Doc.Reader.star, he, Initial.scan, past, Initial.Doc.takeStar]
  simp only [Initial.Doc.Reader.scan, Initial.Doc.Reader.read, empty, ite_self,
    Initial.Doc.shifted, Initial.scan, ite_eq_left past, Initial.Doc.finish]

theorem Input.scanned_bounds (src : Input) {pos : Nat} {g : Goal} {m : Mode} {x : token.Token}
    (hi : Full.Read.scan src.spec pos g m = .ok (specToken x)) :
    x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ (specSource src.src).length :=
  reader.scanned_bounds (src := specSource src.src) (d := ⟨m, src.spec.entry⟩) (x := x) hi

theorem Input.scan_valid (src : Input) {pos : Nat} {goal : Goal} {t : Token} {mode : Mode}
    (h : Full.Read.scan src.spec pos goal mode = .ok t) :
    Full.Read.ValidAt (specSource src.src).length pos t ∧ t.goal = goal ∧
      (t.kind ≠ .eof → pos < t.span.stop) :=
  Full.Read.scan_valid h

theorem Input.scan_progress (src : Input) {pos : Nat} {goal : Goal} {t : Token} {mode : Mode}
    (h : Full.Read.scan src.spec pos goal mode = .ok t) (hn : t.kind ≠ .eof) :
    pos < t.span.stop ∧ t.span.stop ≤ (specSource src.src).length :=
  Full.Read.scan_progress h hn

end seedbed_typescript.parser.reader
