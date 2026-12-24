import Proofs.TypeScript.Check.FullChoiceAccessorCheckBody
import Proofs.TypeScript.Check.FullChoiceDecoratorCheckMarks
import Proofs.TypeScript.Check.FullNameChain
import Proofs.TypeScript.Check.FullOperand
import Spec.TypeScript.Full.CheckDecoratorSteps
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.decorator_check

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

abbrev Found := Reports Full.ChoiceDecoratorCheck.group

def Prefix.view (p : Prefix) : Full.Decorators.Prefix := ⟨p.illegal, p.exported, p.first⟩

def State.view (s : State) : Full.Decorators.State :=
  ⟨s.prior.view, s.closed, s.later, s.restricted⟩

theorem decorator_eq (t : Tag) : decorator t = ok (t.view == .decorator) := by
  cases t <;> rfl

private theorem forbidden_eq (t : Tag) : forbidden t = ok (Full.Decorators.forbidden t.view) := by
  unfold forbidden
  cases t <;> dsimp only <;> rw [Std.bind_ok] <;> rfl

private theorem export_eq (t : Tag) : «export» t = ok (t.view == .exportKeyword) := by
  cases t <;> rfl

private theorem default_eq (t : Tag) : default_tag t = ok (t.view == .defaultKeyword) := by
  cases t <;> rfl

private theorem restricted_eq (t : Tag) :
    restricted t = ok (Full.Decorators.restricted t.view) := by
  cases t <;> rfl

private theorem add_eq (p : Prefix) (t : Tag) :
    add p t ⦃ r => r.view = Full.Decorators.add p.view t.view ⦄ := by
  obtain ⟨a,b,c⟩ := p
  simp only [add, decorator_eq, forbidden_eq, export_eq, Std.bind_ok, Full.Decorators.add,
    Prefix.view]
  cases c <;> cases a <;> cases b <;>
    simp only [core.option.Option.is_some, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Bool.true_or, Bool.false_or] <;>
    exact (WP.spec_ok _).mpr rfl

private theorem closed_eq (was : Bool) (p start : Usize) :
    closed_at was p start = ok (was || decide (p.val ≤ start.val)) := by
  rw [closed_at]
  cases was <;> rfl

private theorem advance_spec {info : Header} {n : Full.Node}
    (p : Usize) (st : State) (hdr : HeaderRel info n) :
    advance p st info ⦃ r => r.view = Full.Decorators.advance p.val st.view n ⦄ := by
  have pos : info.span.start.val = n.span.start := congrArg Span.start hdr.span
  obtain ⟨prior, closed, later, blocked⟩ := st
  simp only [advance, closed_eq, default_eq, restricted_eq, Std.bind_ok, Full.Decorators.advance,
    State.view, ← hdr.tag, ← pos]
  generalize (closed || decide (p.val ≤ info.span.start.val)) = done
  have step : (if done then ok prior else add prior info.tag)
      ⦃ r => r.view = if done then prior.view
        else Full.Decorators.add prior.view info.tag.view ⦄ := by
    cases done
    · exact add_eq _ _
    · exact (WP.spec_ok _).mpr rfl
  apply WP.spec_bind step
  intro r updated
  rw [← updated]
  cases later <;> cases blocked <;>
    by_cases word : (info.tag.view == .defaultKeyword) = true <;>
    simp only [word, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Bool.true_or, Bool.false_or,
      Bool.true_and, Bool.false_and] <;>
    exact (WP.spec_ok _).mpr rfl

private def scanLoop (x : SourceFile) (h : Handle) (slot p : Usize) :
    ListLoop State State where
  run i st := summarize_loop i x h p st slot
  done _ st := ok st
  body i st k := do
    let found ← header x k
    match found with
    | none => ok st
    | some info =>
      let next ← advance p st info
      let j ← i + 1#usize
      summarize_loop j x h p next slot

private theorem unroll (x : SourceFile) (h : Handle) (slot p : Usize) :
    (scanLoop x h slot p).Unroll x h slot := by
  intro i st
  simp only [scanLoop]
  rw [summarize_loop]
  rfl

theorem summarize_spec {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}
    (all : Complete src x) (incoming : At src x h n) (p : Usize) :
    summarize x h p ⦃ r => Full.Decorators.done r.view =
      Full.Decorators.summarize p.val Full.Decorators.empty (n.childrenAt "modifiers") ⦄ := by
  simp only [summarize, empty, Std.bind_ok]
  apply WP.spec_bind (roles.locate_spec (key := 2#usize) (role := "modifiers") all incoming rfl)
  intro got found
  cases found with
  | none absent =>
    rw [(Full.CheckView.absence _ _ absent).1, Full.Decorators.nil]
    exact (WP.spec_ok _).mpr rfl
  | @some slot pos =>
    let goal := Full.Decorators.summarize p.val Full.Decorators.empty (n.childrenAt "modifiers")
    refine ListLoop.correct (scanLoop x h slot p) all incoming pos (unroll x h slot p)
      (fun _ st xs => Full.Decorators.summarize p.val st.view xs = goal)
      (fun r => Full.Decorators.done r.view = goal) ?_ ?_ 0#usize
      ⟨⟨false,false,none⟩,false,false,false⟩ rfl
    · intro i st eq
      rw [Full.Decorators.nil] at eq
      exact (WP.spec_ok _).mpr eq
    · intro i st k v vs eq present room again
      rw [Full.Decorators.cons] at eq
      simp only [scanLoop]
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      apply WP.spec_bind (advance_spec p st hdr)
      intro next updated
      step as ⟨j, move⟩
      exact again j next move (by
        change Full.Decorators.summarize p.val next.view vs = goal
        rwa [updated])

end seedbed_typescript.check.decorator_check
