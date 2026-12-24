import Proofs.TypeScript.Parser.FullCheckDispatch
import Spec.TypeScript.Full.CheckSlotModifiers
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}
variable {mods : Items} {base : NodeId} {ms : Initial.Items Full.Node} {u : Full.Node}

theorem styled_spec (h : Many src x mods ms) (ambient : Bool) :
    (do let f ← part.styled mods ambient; ok (some f)) ⦃ r => Read src x r
      (some ⟨"modifiers", .many (some (Full.styledModifiers ms ambient))⟩) ⦄ := by
  cases ambient <;>
    simp only [part.styled, many, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, WP.spec_ok]
  · exact .cell rfl (.many h)
  · exact .cell rfl (.ambient h)

theorem class_style_spec (raw : Node) (head : Head x base u) :
    part.class_style x.parser raw base ⦃ r =>
      r = (raw.context.class_member.any (·.declared) && namedField u.kind) ⦄ := by
  unfold part.class_style
  cases raw.context.class_member with
  | none => exact (WP.spec_ok _).mpr rfl
  | some flags =>
    simp only [Option.any]
    cases flags.declared with
    | false => exact (WP.spec_ok _).mpr rfl
    | true =>
      simp only [↓reduceIte, Bool.true_and]
      apply WP.spec_bind (head raw.span none)
      rintro _ ⟨info, rfl, tag, _, _⟩
      dsimp only
      rw [← tag]
      cases info.tag <;> exact (WP.spec_ok _).mpr rfl

inductive Merge (raw : Node) (mods : Items) (base : NodeId) (ambient : Bool)
    (u : Full.Node) : Prop
  | member (form : raw.kind = .ModifiedTypeMember mods base) (off : ambient = false)
  | declaration (form : raw.kind = .ModifiedDeclaration mods base ambient)
  | named (form : raw.kind = .ModifiedClassMember mods base)
      (bit : ambient = (raw.context.class_member.any (·.declared) && namedField u.kind))

theorem merged (d : Decoded src x i raw v) (next : Ready src x base u)
    (lt : base.val < i.val) (many : Many src x mods ms) (ambient : Bool)
    (shape : Merge raw mods base ambient u)
    (same : Decorated (Full.styledModifiers ms ambient) u v) : Ready src x i v := by
  constructor
  · intro span deny
    rw [part.underlying, part.underlying_loop, d.node_eq]
    simp only [Std.bind_ok, same.kind, same.flags]
    have cont := next.head span deny
    cases shape with
    | member form _ | declaration form | named form _ =>
      simp only [form, ite_eq_right (show ¬base ≥ i by scalar_tac)]
      exact cont
  · intro k
    rw [arena_unroll d k]
    by_cases zero : k = 0#usize
    · subst k
      rw [same.values]
      cases shape with
      | member form off =>
        subst ambient
        simp only [form, ownerBase, ownedField, ↓reduceIte]
        exact styled_spec many false
      | declaration form =>
        simp only [form, ownerBase, ownedField, ↓reduceIte]
        exact styled_spec many ambient
      | named form bit =>
        simp only [form, ownerBase, ownedField, ↓reduceIte]
        apply WP.spec_bind (class_style_spec raw next.head)
        rintro answer eq
        rw [← bit] at eq
        rw [eq]
        exact styled_spec many ambient
    · rw [decorated_index same k.val (by scalar_tac)]
      cases shape with
      | member form _ | declaration form | named form _ =>
        simp only [form, ownerBase, ite_eq_right zero, ite_eq_right (show ¬base ≥ i by scalar_tac)]
        exact next.rows k

def Earlier (src : Source) (x : SourceFile) (i : NodeId) : Prop :=
  ∀ {j : NodeId} {w}, j.val < i.val → Means src x.parser j w → Ready src x j w

theorem modified_class (d : Decoded src x i raw v)
    (kind : raw.kind = .ModifiedClassMember mods base) (ih : Earlier src x i) :
    Ready src x i v := by
  have read := d.result
  simp only [decodeNode, d.bounds, kind] at read
  obtain ⟨ms, u, hm, hu, bare, _, rfl⟩ := resolveModifiedClass_some read
  have child := resolve_child (parent := i) (a := x.parser) hu
  have cache : raw.context.class_member.any (·.declared) =
      ms.values.any (fun m => m.kind == .declareKeyword) := by
    obtain ⟨a, ha, ra⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj (hm.symm.trans ha)
    obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp ra
    cases Option.some.inj (hu.symm.trans hb)
    split at rb
    next valid => exact valid.2.2.2.2
    next => contradiction
  exact merged d (ih child.1 child.2) child.1 (CoversIds.many (prior x src i) hm) _
    (.named kind (by rw [cache])) (classRows ms bare)

theorem modified_declaration (d : Decoded src x i raw v) {amb : Bool}
    (kind : raw.kind = .ModifiedDeclaration mods base amb) (ih : Earlier src x i) :
    Ready src x i v := by
  have read := d.result
  simp only [decodeNode, d.bounds, kind] at read
  obtain ⟨ms, u, hm, hu, bare, _, rfl⟩ := resolveModifiedDeclaration_some read
  have child := resolve_child (parent := i) (a := x.parser) hu
  exact merged d (ih child.1 child.2) child.1 (CoversIds.many (prior x src i) hm) amb
    (.declaration kind) (declarationRows _ bare)

theorem modified_member (d : Decoded src x i raw v)
    (kind : raw.kind = .ModifiedTypeMember mods base) (ih : Earlier src x i) :
    Ready src x i v := by
  have read := d.result
  simp only [decodeNode, d.bounds, kind] at read
  obtain ⟨ms, u, hm, hu, bare, _, rfl⟩ := resolveModifiedMember_some read
  have child := resolve_child (parent := i) (a := x.parser) hu
  exact merged d (ih child.1 child.2) child.1 (CoversIds.many (prior x src i) hm) false
    (.member kind rfl) (memberRows ms bare)

end seedbed_typescript.parser.full.check_view
