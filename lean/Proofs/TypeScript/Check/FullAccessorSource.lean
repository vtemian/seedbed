import Proofs.TypeScript.Check.FullSignatureReads
import Proofs.TypeScript.Check.FullChoiceAccessorCheckMarks
import Proofs.TypeScript.Lexical.ReadCharacter
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.accessor_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file
open signatures

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}
  {s : Stack} {fs : List Full.CheckCursor.Frame}

open scanner.utf8

abbrev Found := Reports Full.ChoiceAccessorCheck.group

theorem report_spec {emit : Result Issue} {answer : Full.Signatures.Accessor}
    (seen : emit ⦃ i => Found (some i) answer ⦄) :
    (do let i ← emit; ok (some i)) ⦃ r => Found r answer ⦄ := by
  apply WP.spec_bind seen
  intro i hit
  exact (WP.spec_ok _).mpr hit

private theorem read_end (bytes : Slice U8) (stop width start : Usize)
    (pos : start.val = stop.val - width.val) :
    (do
      let r ← scan_source_character bytes start
      match r with
      | .Ok opt =>
        match opt with
        | none => ok none
        | some u =>
          if u.next = stop then ok (some (⟨start, stop⟩ : text.Span)) else ok none
      | .Err _ => ok none)
      ⦃ r => r.map specSpan = Full.Signatures.ending (specSource bytes) stop.val width.val ⦄ := by
  apply WP.spec_bind (scan_source_character_spec bytes start)
  intro r eq
  rw [Full.Signatures.ending, ← pos, ← eq]
  cases r with
  | Err => exact (WP.spec_ok _).mpr rfl
  | Ok opt =>
    cases opt with
    | none => exact (WP.spec_ok _).mpr rfl
    | some u =>
      by_cases endAt : u.next = stop
      · simp [endAt, specCharacter, specSpan, WP.spec_ok]
      · have diff : u.next.val ≠ stop.val := by scalar_tac
        simp [endAt, diff, specCharacter, WP.spec_ok]

private theorem ending_spec (bytes : Slice U8) (stop width : Usize) :
    ending bytes stop width ⦃ r => r.map specSpan =
      Full.Signatures.ending (specSource bytes) stop.val width.val ⦄ := by
  rw [ending, lift, Std.bind_ok]
  refine read_end bytes stop width (core.num.Usize.saturating_sub stop width) ?_
  change (BitVec.ofNat UScalarTy.Usize.numBits (max 0 (stop.val - width.val))).toNat =
    stop.val - width.val
  rw [BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) stop.bv.isLt)

theorem last_scalar_spec (bytes : Slice U8) (stop : Usize) :
    last_scalar bytes stop ⦃ r => r.map specSpan =
      Full.Signatures.lastScalar (specSource bytes) stop.val [1, 2, 3, 4] ⦄ := by
  rw [last_scalar]
  apply WP.spec_bind (ending_spec bytes stop 1#usize)
  intro a ha
  have aeq : (1#usize).val = 1 := rfl
  rw [aeq] at ha
  rw [Full.Signatures.lastScalar, ← ha]
  cases a with
  | some => exact (WP.spec_ok _).mpr rfl
  | none =>
    apply WP.spec_bind (ending_spec bytes stop 2#usize)
    intro b hb
    simp only [Option.map_none, Full.Signatures.lastScalar]
    rw [show (2#usize).val = 2 from rfl] at hb
    rw [← hb]
    cases b with
    | some => exact (WP.spec_ok _).mpr rfl
    | none =>
      apply WP.spec_bind (ending_spec bytes stop 3#usize)
      intro c hc
      rw [show (3#usize).val = 3 from rfl] at hc
      rw [← hc]
      cases c with
      | some => exact (WP.spec_ok _).mpr rfl
      | none =>
        apply WP.spec_mono (ending_spec bytes stop 4#usize)
        intro r hr
        rw [show (4#usize).val = 4 from rfl] at hr
        rw [← hr]
        cases r <;> rfl

theorem layout {k : Full.Kind} (on : k.accessor = true) :
    k.layout[3]? = some (.many "parameters") ∧
    (k.layout.map Full.Slot.name)[2]? = some "typeParameters" ∧
    (k.layout.map Full.Slot.name)[0]? = some "modifiers" := by
  have kinds : k = .getAccessor ∨ k = .setAccessor := by simpa [Full.Kind.accessor] using on
  rcases kinds with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

private theorem abstract_tag_eq (tag : Tag) :
    abstract_tag tag = ok (tag.view == .abstractKeyword) := by
  cases tag <;> rfl

private theorem abstract_loop {bytes : Source} (all : Complete bytes x)
    (incoming : At bytes x h n)
    (slot : (n.kind.layout.map Full.Slot.name)[(0#usize).val]? = some "modifiers") (i : Usize) :
    abstract_member_loop i x h ⦃ b => b =
      ((n.childrenAt "modifiers").drop i.val).any (·.kind == .abstractKeyword) ⦄ := by
  rw [abstract_member_loop]
  apply WP.spec_bind (roles.child_room_spec (k := 0#usize) (role := "modifiers")
    all incoming slot i)
  rintro r ⟨rel, room⟩
  generalize hs : (n.childrenAt "modifiers")[i.val]? = opt at rel
  cases rel with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp hs)]
    exact (WP.spec_ok _).mpr rfl
  | @some k v present =>
    obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp hs
    have size := room k rfl
    rw [List.drop_eq_getElem_cons inside, eq, List.any_cons]
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [abstract_tag_eq, hdr.tag, Std.bind_ok]
    cases v.kind == .abstractKeyword with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      step as ⟨next, move⟩
      rw [← move]
      exact abstract_loop all incoming slot next
termination_by (n.childrenAt "modifiers").length - i.val
decreasing_by scalar_decr_tac

theorem abstract_at_spec {bytes : Source} (all : Complete bytes x)
    (incoming : At bytes x h n)
    (slot : (n.kind.layout.map Full.Slot.name)[(0#usize).val]? = some "modifiers") :
    abstract_member x h ⦃ r => r = n.hasModifier .abstractKeyword ⦄ := by
  rw [abstract_member]
  exact abstract_loop all incoming slot 0#usize

theorem abstract_member_spec {bytes : Source} (all : Complete bytes x)
    (incoming : At bytes x h n) (on : n.kind.accessor = true) :
    abstract_member x h ⦃ r => r = n.hasModifier .abstractKeyword ⦄ := by
  exact abstract_at_spec all incoming (layout on).2.2

end seedbed_typescript.check.accessor_check
