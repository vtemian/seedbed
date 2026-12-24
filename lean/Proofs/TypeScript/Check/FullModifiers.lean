import Proofs.TypeScript.Parser.FullCheckListLoop
import Spec.TypeScript.Full.CheckModifierSteps
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.modifiers

open Spec.TypeScript
open parser.full parser.full.check_stack parser.full.check_view parser.full.source_file

def Seen.view (s : Seen) : Full.Modifiers.Seen where
  isPublic := s.public
  isPrivate := s.private
  isProtected := s.protected
  accessor := s.accessor
  readonly := s.readonly
  exported := s.export
  defaulted := s.default
  declared := s.declare
  isAbstract := s.is_abstract
  overriding := s.overriding.map specSpan
  inStatic := s.in_static.map specSpan
  waits := s.waits.map specSpan

def Word.view : Word → Option Full.Kind
  | .Public => some .publicKeyword
  | .Private => some .privateKeyword
  | .Protected => some .protectedKeyword
  | .Override => some .overrideKeyword
  | .Static => some .staticKeyword
  | .Accessor => some .accessorKeyword
  | .Readonly => some .readonlyKeyword
  | .Export => some .exportKeyword
  | .Default => some .defaultKeyword
  | .Declare => some .declareKeyword
  | .Abstract => some .abstractKeyword
  | .Async => some .asyncKeyword
  | .Const => some .constKeyword
  | .Decorator => some .decorator
  | .Other => none

def listed : List Full.Kind :=
  [.publicKeyword, .privateKeyword, .protectedKeyword, .overrideKeyword, .staticKeyword,
    .accessorKeyword, .readonlyKeyword, .exportKeyword, .defaultKeyword, .declareKeyword,
    .abstractKeyword, .asyncKeyword, .constKeyword, .decorator]

inductive Names : Word → Full.Kind → Prop
  | word {w : Word} {k : Full.Kind} (same : w.view = some k) : Names w k
  | other {k : Full.Kind} (off : listed.contains k = false) : Names .Other k

private def choose : Full.Kind → Word
  | .publicKeyword => .Public
  | .privateKeyword => .Private
  | .protectedKeyword => .Protected
  | .overrideKeyword => .Override
  | .staticKeyword => .Static
  | .accessorKeyword => .Accessor
  | .readonlyKeyword => .Readonly
  | .exportKeyword => .Export
  | .defaultKeyword => .Default
  | .declareKeyword => .Declare
  | .abstractKeyword => .Abstract
  | .asyncKeyword => .Async
  | .constKeyword => .Const
  | .decorator => .Decorator
  | _ => .Other

private theorem word_eq (t : Tag) : word t = ok (choose t.view) := by
  cases t <;> simp only [word, outer, access, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem choose_names (k : Full.Kind) : Names (choose k) k := by
  cases k <;> first
    | exact Names.word rfl
    | exact Names.other rfl

theorem word_spec (t : Tag) : word t ⦃ w => Names w t.view ⦄ := by
  rw [word_eq]
  exact (WP.spec_ok _).mpr (choose_names t.view)

theorem empty_spec : empty ⦃ s => s.view = Full.Modifiers.collect [] ⦄ :=
  (WP.spec_ok _).mpr rfl

theorem listed_off {k : Full.Kind} (off : listed.contains k = false) {j : Full.Kind}
    (mem : listed.contains j = true) : (k == j) = false := by
  apply beq_eq_false_iff_ne.mpr
  rintro rfl
  rw [off] at mem
  cases mem

theorem add_spec {s : Seen} {w : Word} {xs : List Full.Node} {m : Full.Node} {span : text.Span}
    (before : s.view = Full.Modifiers.collect xs) (names : Names w m.kind)
    (at_ : specSpan span = m.span) :
    add s w span ⦃ r => r.view = Full.Modifiers.collect (m :: xs) ⦄ := by
  have next : Full.Modifiers.collect (m :: xs) =
      { isPublic := m.kind == .publicKeyword || s.view.isPublic
        isPrivate := m.kind == .privateKeyword || s.view.isPrivate
        isProtected := m.kind == .protectedKeyword || s.view.isProtected
        accessor := m.kind == .accessorKeyword || s.view.accessor
        readonly := m.kind == .readonlyKeyword || s.view.readonly
        exported := m.kind == .exportKeyword || s.view.exported
        defaulted := m.kind == .defaultKeyword || s.view.defaulted
        declared := m.kind == .declareKeyword || s.view.declared
        isAbstract := m.kind == .abstractKeyword || s.view.isAbstract
        overriding := if m.kind == .overrideKeyword then some m.span else s.view.overriding
        inStatic := if m.kind == .staticKeyword then some m.span else s.view.inStatic
        waits := if m.kind == .asyncKeyword then some m.span else s.view.waits } := by
    rw [before]
    simp only [Full.Modifiers.collect, Full.Modifiers.has_cons, Full.Modifiers.spot_cons]
  rw [next, ← at_]
  clear next before at_
  generalize m.kind = k at names ⊢
  cases names with
  | word same =>
    cases w <;> cases same <;> exact (WP.spec_ok _).mpr rfl
  | other off =>
    have no := fun {j} => listed_off off (j := j)
    simp only [no (j := .publicKeyword) rfl, no (j := .privateKeyword) rfl,
      no (j := .protectedKeyword) rfl, no (j := .overrideKeyword) rfl, no (j := .staticKeyword) rfl,
      no (j := .accessorKeyword) rfl, no (j := .readonlyKeyword) rfl, no (j := .exportKeyword) rfl,
      no (j := .defaultKeyword) rfl, no (j := .declareKeyword) rfl, no (j := .abstractKeyword) rfl,
      no (j := .asyncKeyword) rfl]
    exact (WP.spec_ok _).mpr rfl

variable {src : Source} {x : SourceFile} {h : Handle} {n : Full.Node}

private def scanLoop (x : SourceFile) (h : Handle) (slot : Usize) : ListLoop Seen Seen where
  run i st := collect_loop i x h st slot
  done _ st := ok st
  body i st k := do
    let found ← header x k
    match found with
    | none => ok st
    | some info =>
      let w ← word info.tag
      let next ← add st w info.span
      let j ← i + 1#usize
      collect_loop j x h next slot

private theorem unroll (x : SourceFile) (h : Handle) (slot : Usize) :
    (scanLoop x h slot).Unroll x h slot := by
  intro i st
  simp only [scanLoop]
  rw [collect_loop]
  rfl

theorem collect_spec (all : Complete src x) (node : At src x h n) :
    collect x h ⦃ r => r.view =
      Full.Modifiers.collect (n.childrenAt "modifiers").reverse ⦄ := by
  rw [collect]
  apply WP.spec_bind empty_spec
  intro start fresh
  apply WP.spec_bind (roles.locate_spec (key := 2#usize) (role := "modifiers") all node rfl)
  intro got found
  cases found with
  | none absent =>
    rw [(Full.CheckView.absence _ _ absent).1]
    exact (WP.spec_ok _).mpr fresh
  | @some slot pos =>
    let goal := (n.childrenAt "modifiers").reverse
    refine ListLoop.correct (scanLoop x h slot) all node pos (unroll x h slot)
      (fun _ st ps => ∃ xs, st.view = Full.Modifiers.collect xs ∧ ps.reverse ++ xs = goal)
      (fun r => r.view = Full.Modifiers.collect goal) ?_ ?_ 0#usize start
      ⟨[], fresh, List.append_nil _⟩
    · rintro i st ⟨xs, eq, rfl⟩
      exact (WP.spec_ok _).mpr eq
    · rintro i st k v vs ⟨xs, eq, whole⟩ present room again
      simp only [scanLoop]
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      apply WP.spec_bind (word_spec info.tag)
      intro w names
      rw [hdr.tag] at names
      apply WP.spec_bind (add_spec eq names hdr.span)
      intro next updated
      step as ⟨j, move⟩
      refine again j next move ⟨v :: xs, updated, ?_⟩
      rwa [List.reverse_cons, List.append_assoc] at whole

theorem has_reverse (xs : List Full.Node) (k : Full.Kind) :
    Full.Modifiers.has xs.reverse k = Full.Modifiers.has xs k := List.any_reverse

end seedbed_typescript.check.modifiers
