import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadNamedEntryRun
import Spec.TypeScript.Full.CommaAfterRun
import Spec.TypeScript.Full.ProbeParameterTail

namespace Spec.TypeScript.Full

open Initial

def probeParameterNext (src : Read.Input) (d : Nat) (extra : Rule → Bool) (ctx : Context)
    (start : Nat) (items : Items Node) (fuel : Nat) (entry : Reply ProbeEntry) : Reply Delimited :=
  match entry with
  | .fail .miss => probeParameterFinish src ctx start items
  | .fail why => .fail why
  | .hit part q first => prependReply first
      (probeParameterTail src d extra ctx start (pushProbeParameter items part q) fuel)

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos start d fuel : Nat}
  {extra : Rule → Bool} {items : Items Node} {value : Node} {entry : Reply ProbeEntry}

theorem probeParameterTail_step (valid : items.span.stop ≤ src.bytes.length) (fuel : Nat) :
    probeParameterTail src d extra ctx start items (fuel + 1) =
      probeParameterNext src d extra ctx start items fuel
        (probeParameterRead src d extra ctx items.span.stop) :=
  probeParameterTail_succ valid fuel

theorem probeParameterQuestion_committed :
    probeParameterQuestion src call ctx pos ≠ .fail .miss := by
  unfold probeParameterQuestion probeOptionalToken
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp
  | ok t =>
    by_cases h : t.kind = .question <;> simp only [h, ↓reduceIte] <;>
      exact probePrepend_committed probeParameterAnnotation_committed

theorem probeParameterNext_prepend (first : Derivation) (committed : entry ≠ .fail .miss) :
    probeParameterNext src d extra ctx start items fuel (prependReply first entry) =
      prependReply first (probeParameterNext src d extra ctx start items fuel entry) := by
  cases entry with
  | fail why => cases why <;> first | contradiction | rfl
  | hit part q tr => exact (prependReply_append first tr
      (probeParameterTail src d extra ctx start (pushProbeParameter items part q) fuel)).symm

theorem probeParameterNext_comma :
    probeParameterNext src d extra ctx start items fuel
        (probeParameterComma src ctx (some value) pos) =
      match commaAfterReply src ctx items value pos with
      | .fail why => .fail why
      | .hit done _ tr =>
        prependReply tr (probeParameterTail src d extra ctx start done fuel) := by
  unfold probeParameterComma probeOptionalToken commaAfterReply Read.namedCommaReply Read.namedCommaToken
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => by_cases h : t.kind = .comma <;> simp only [h, ↓reduceIte] <;> rfl

theorem probePrepend_empty {α : Type} (reply : Reply α) :
    prependReply {} reply = reply := by
  cases reply <;> rfl

theorem probeParameterNext_separator :
    probeParameterNext src d extra ctx start items fuel (probeParameterComma src ctx none pos) =
      match Read.namedCommaReply src ctx pos with
      | .fail .miss => probeParameterTail src d extra ctx start
          ⟨⟨items.span.start, pos⟩, items.values, false⟩ fuel
      | .fail why => .fail why
      | .hit _ q tr => prependReply tr (probeParameterTail src d extra ctx start
          ⟨⟨items.span.start, q⟩, items.values, true⟩ fuel) := by
  unfold probeParameterComma probeOptionalToken Read.namedCommaReply Read.namedCommaToken
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t =>
    by_cases h : t.kind = .comma
    · simp [h, probeParameterNext, pushProbeParameter]
    · simp [h, probeParameterNext, pushProbeParameter, probePrepend_empty]

end Spec.TypeScript.Full
