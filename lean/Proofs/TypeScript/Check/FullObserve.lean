import Spec.TypeScript.Full.CheckChoiceFields
import Proofs.TypeScript.Parser.FullCheckChoice
import Proofs.TypeScript.Parser.FullCheckRoles
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.observe

open Spec.TypeScript parser.full.check_stack parser.full.check_view parser.full.source_file
open Full.ChoicePlan

variable {src : Source} {file : SourceFile} {h : Handle} {n : Full.Node}
  {slot : Usize} {role : String}

theorem child_span_spec (all : Complete src file) (incoming : At src file h n)
    (position : (n.kind.layout.map Full.Slot.name)[slot.val]? = some role) :
    child_span file h slot ⦃ r => r.map specSpan = (Probe.read ⟨role, .childSpan⟩ n) ⦄ := by
  rw [child_span, Probe.read]
  apply WP.spec_bind (at_spec all incoming position)
  intro r rel
  generalize n.atRole role = got at rel ⊢
  cases rel with
  | none => exact (WP.spec_ok _).mpr rfl
  | some present =>
    apply WP.spec_bind (all.header present)
    rintro _ ⟨_, rfl, hdr⟩
    exact (WP.spec_ok _).mpr (congrArg some hdr.span)

theorem inner_range_spec (all : Complete src file) (incoming : At src file h n)
    (position : n.kind.layout[slot.val]? = some (.optionalMany role) ∨
      n.kind.layout[slot.val]? = some (.many role)) :
    inner_range file h slot ⦃ r => r.map specSpan = (Probe.read ⟨role, .innerRange⟩ n) ⦄ := by
  have pos : (n.kind.layout.map Full.Slot.name)[slot.val]? = some role := by
    rcases position with a | b
    · rw [List.getElem?_map, a]; rfl
    · rw [List.getElem?_map, b]; rfl
  have seq : n.childrenAt role = (n.itemsAt role).toList.flatMap Initial.Items.values := by
    rcases position with a | b
    · exact Full.CheckView.optional_at a
    obtain ⟨xs, one, many⟩ := Full.CheckView.many_at b
    simp [one, many]
  have first := child_span_spec (slot := slot) all incoming pos
  rw [Probe.read, Full.CheckView.atRole_eq, seq] at first
  rw [inner_range, Probe.read]
  apply WP.spec_bind (group_spec (k := slot) all incoming pos)
  intro found rel
  generalize n.itemsAt role = got at rel first ⊢
  cases rel with
  | none => exact (WP.spec_ok _).mpr rfl
  | @some m xs bounds _ _ =>
    have read : child_span file h slot ⦃ r => r.map specSpan = xs.values.head?.map Full.Node.span ⦄ := by
      simpa using first
    apply WP.spec_bind read
    intro start hs
    simp only [Option.map_some]
    generalize xs.values.head? = head at hs ⊢
    cases start with
    | none =>
      cases head with
      | some => cases hs
      | none => exact (WP.spec_ok _).mpr (congrArg some bounds)
    | some sp =>
      cases head with
      | none => cases hs
      | some node =>
        have left : sp.start.val = node.span.start := congrArg Span.start (Option.some.inj hs)
        have right : m.span.stop.val = xs.span.stop := congrArg Span.stop bounds
        exact (WP.spec_ok _).mpr (by simp [specSpan, left, right])

theorem arm_spec {r : Rule} {g : Full.ChoiceGroup r} {a : Arm r} {rest : List (Arm r)}
    {read : Result (Option text.Span)} {priority : Usize} {tail : Result (Option Issue)}
    (pos : (a.key, priority.val) ∈ g.rows)
    (field : read ⦃ x => x.map specSpan = a.probe.read n ⦄)
    (later : tail ⦃ hit => Reports g hit (inspect n rest) ⦄) :
    (do let s ← read
        match s with
        | none => tail
        | some span => ok (some (⟨priority, span⟩ : Issue))) ⦃ hit => Reports g hit (inspect n (a :: rest)) ⦄ := by
  apply WP.spec_bind field
  intro got hg
  rw [inspect, ← hg]
  cases got with
  | some => exact (WP.spec_ok _).mpr (.hit pos rfl)
  | none => exact later

end seedbed_typescript.check.observe
