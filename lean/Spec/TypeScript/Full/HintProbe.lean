import Spec.TypeScript.Full.HintReport

namespace Spec.TypeScript.Full

open Initial

def hintReply (ts : List Token) : Reply Delimited → Bool
  | .fail (.syntaxError pos) => importDot pos ts
  | .hit _ _ tr => (HintReport.ofTrace tr).imported
  | .fail _ => false

def hintAt (src : Source) (ctx : Context) (ts : List Token) (stop : Nat) : Bool :=
  match scan src stop .typeDelimiter ctx.mode with
  | .error _ => false
  | .ok t => t.kind == .less &&
    hintReply ts (run grammar src (ranks.fuel src) .type_arguments (ctx.enter .typeProbe) stop)

theorem typeProbeImport_eq (src : Source) (ctx : Context) (tr : Derivation) :
    typeProbeImport src ctx tr =
      tr.marks.any (fun m => m.rule == .left_hand_side && hintAt src ctx tr.tokens m.stop) := by
  unfold typeProbeImport
  apply congrArg (List.any tr.marks)
  funext m
  unfold hintAt
  cases scan src m.stop .typeDelimiter ctx.mode with
  | error => rfl
  | ok t =>
    cases run grammar src (ranks.fuel src) .type_arguments (ctx.enter .typeProbe) m.stop with
    | fail e => cases e <;> rfl
    | hit => rfl

theorem typeProbeImport_stops (src : Source) (ctx : Context) (tr : Derivation)
    (stops : List Nat) (complete : ∀ p, p ∈ stops ↔ (HintReport.ofTrace tr).left p = true) :
    typeProbeImport src ctx tr = stops.any (hintAt src ctx tr.tokens) := by
  rw [typeProbeImport_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨m, hm, left, found⟩
    refine ⟨m.stop, (complete m.stop).mpr ?_, found⟩
    exact List.any_eq_true.mpr ⟨m, hm, by simp [left]⟩
  · rintro ⟨p, hp, found⟩
    have observed := (complete p).mp hp
    simp only [HintReport.ofTrace, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at observed
    obtain ⟨m, hm, left, rfl⟩ := observed
    exact ⟨m, hm, by simp [left], found⟩

def hintFinish (src : Source) (ctx : Context) (ts : List Token)
    (direct : ImportHints) (stops : List Nat) : ImportHints :=
  if !ts.any (fun t => t.kind == .kwImport) then {}
  else if direct.dynamic || !ts.any (fun t => t.kind == .less || t.kind == .leftShift) then direct
  else direct.merge { dynamic := stops.any (hintAt src ctx ts) }

abbrev directHints (src : Source) (mode : Mode) (n : Node) : ImportHints :=
  n.preorder.foldl (fun h child => h.merge (child.importHints src mode)) {}

theorem hints_stops {src : Source} {kind : FileKind} (e : FileElement src kind)
    (stops : List Nat)
    (complete : ∀ p, p ∈ stops ↔ (HintReport.ofTrace e.trace).left p = true) :
    e.hints = hintFinish src (e.pass.context kind) e.trace.tokens
      (directHints src kind.mode e.node) stops := by
  unfold FileElement.hints hintFinish
  dsimp only
  rw [typeProbeImport_stops _ _ _ stops complete]
  change (if !e.trace.tokens.any (fun t => t.kind == .kwImport) then {} else
    let direct := directHints src kind.mode e.node
    direct.merge { dynamic := !direct.dynamic &&
        e.trace.tokens.any (fun t => t.kind == .less || t.kind == .leftShift) &&
        (stops.any (hintAt src (e.pass.context kind) e.trace.tokens)) }) = _
  cases directHints src kind.mode e.node with
  | mk d m =>
    cases d <;> cases e.trace.tokens.any (fun t => t.kind == .less || t.kind == .leftShift) <;>
      simp [ImportHints.merge]

end Spec.TypeScript.Full
