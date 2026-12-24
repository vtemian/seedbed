import Spec.TypeScript.Full.ReadEntityRun

namespace Spec.TypeScript.Full.Read

open Initial

variable {src : Input} {ctx : Context} {pos d stop fuel : Nat} {n head : Node} {tr : Derivation}

private theorem first_cursor
    (hit : Read.run grammar src d .identifier_or_keyword ctx pos = .hit n stop tr) :
    n.span.start ≤ stop ∧ stop ≤ src.length := by
  cases d with
  | zero => cases hit
  | succ d =>
    rw [run_identifier_or_keyword, identifierOrKeywordReply] at hit
    cases d with
    | zero => cases hit
    | succ d =>
      rw [run_property_identifier] at hit
      cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
      | error => rw [hs] at hit; cases hit
      | ok t =>
        have valid := (Read.scan_valid (src := src) (mode := ctx.mode)
          (pos := pos) (goal := .normal) (t := t) hs).1
        have bounds : t.span.start ≤ t.span.stop ∧ t.span.stop ≤ src.length := by
          refine ⟨?_, valid.1.bounds.2⟩
          have order := valid.2.2
          split at order
          · simp only [order, Nat.le_refl]
          · exact Nat.le_of_lt order
        rw [hs, nameReply] at hit
        split at hit
        · cases hit; exact bounds
        · simp only [markReply, choiceReply, Leaf.read] at hit
          split at hit
          · cases hit; exact bounds
          · contradiction

private theorem rest_cursor (lo : head.span.start ≤ pos) (hi : pos ≤ src.length)
    (hit : entityRest src ctx pos d head fuel = .hit n stop tr) :
    n.span.start ≤ stop ∧ stop ≤ src.length := by
  induction fuel generalizing pos head tr with
  | zero => cases hit
  | succ fuel ih =>
    rw [entityRest_succ] at hit
    cases part : Read.run grammar src d .qualified_name ctx pos with
    | fail why =>
      rw [part] at hit
      cases why <;> try contradiction
      change entityFinish src ctx pos head = .hit n stop tr at hit
      unfold entityFinish at hit
      split at hit
      · contradiction
      next t ht =>
        split at hit
        · cases hit
          have range := (Read.scan_valid (src := src) (mode := ctx.mode)
            (pos := pos) (goal := .normal) (t := t) ht).1.1.bounds
          exact ⟨Nat.le_trans lo range.1, range.2⟩
        · cases hit; exact ⟨lo, hi⟩
    | hit right next first =>
      rw [part] at hit
      have advance := entityPart_progress part
      cases tail : entityRest src ctx next d (Node.qualify ctx head right) fuel with
      | fail => simp [tail, prependReply] at hit
      | hit value last rest =>
        simp only [tail, prependReply] at hit
        cases hit
        exact ih (head := Node.qualify ctx head right) (Nat.le_trans lo (Nat.le_of_lt advance.1)) advance.2 tail

theorem entity_cursor (hit : Read.run grammar src d .entity_name ctx pos = .hit n stop tr) :
    n.span.start ≤ stop ∧ stop ≤ src.length := by
  cases d with
  | zero => cases hit
  | succ d =>
    rw [run_entity_name, entityNameReply] at hit
    cases first : Read.run grammar src d .identifier_or_keyword ctx pos with
    | fail => rw [first] at hit; cases hit
    | hit head q initial =>
      rw [first] at hit
      obtain ⟨lo, hi⟩ := first_cursor first
      cases tail : entityRest src ctx q d head (src.bytes.length - q + 1) with
      | fail => simp [tail, prependReply] at hit
      | hit value last rest =>
        simp only [tail, prependReply] at hit
        cases hit
        exact rest_cursor lo hi tail

end Spec.TypeScript.Full.Read
