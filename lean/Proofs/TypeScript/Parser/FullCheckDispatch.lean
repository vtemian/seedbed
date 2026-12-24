import Proofs.TypeScript.Parser.FullCheckVirtual
import Proofs.TypeScript.Parser.Parse
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_view

open Spec.TypeScript
open check_stack
open source_file
open Full.CheckView hiding field

variable {src : Source} {x : SourceFile} {i : NodeId} {raw : Node} {v : Full.Node}

def forwarded : Kind → Bool
  | .ModifiedClassMember .. | .ModifiedTypeMember .. | .ModifiedDeclaration ..
  | .LoopDeclarations _ | .ModifiedParameter .. | .TypeOfImport _ => true
  | _ => false

structure Inline (src : Source) (x : SourceFile) (i : NodeId) (raw : Node) (v : Full.Node) :
    Prop where
  head : part.direct_header raw ⦃ r => ∃ h, r = some h ∧ HeaderRel h v ⦄
  slots : ∀ k, part.inline_field x.parser raw i k ⦃ r => Read src x r (fields v)[k.val]? ⦄

def overrideIn (f : Full.Flags) (deny : Option Bool) : Full.Flags :=
  match deny with
  | none => f
  | some b => {f with disallowIn := b}

def Head (x : SourceFile) (i : NodeId) (v : Full.Node) : Prop :=
  ∀ (span : text.Span) (deny : Option Bool), part.underlying x.parser i span deny ⦃ r =>
    ∃ h, r = some h ∧ h.tag.view = v.kind ∧ h.span = span ∧
      h.flags.view = overrideIn v.flags deny ⦄

def Rows (src : Source) (x : SourceFile) (i : NodeId) (v : Full.Node) : Prop :=
  ∀ k, part.arena x.parser i k ⦃ r => Read src x r (fields v)[k.val]? ⦄

structure Ready (src : Source) (x : SourceFile) (i : NodeId) (v : Full.Node) : Prop where
  head : Head x i v
  rows : Rows src x i v

def ownerBase (slot : Usize) : Kind → Option NodeId
  | .ModifiedParameter _ base | .ModifiedTypeMember _ base | .ModifiedDeclaration _ base _
  | .ModifiedClassMember _ base => if slot = 0#usize then none else some base
  | .LoopDeclarations base => some base
  | .TypeOfImport base => if slot = 4#usize then none else some base
  | _ => none

def ownedField (s : Parser) (raw : Node) (i : NodeId) (slot : Usize) :
    Kind → Result (Option Field)
  | .ModifiedParameter mods _ | .ModifiedTypeMember mods _ => do
    let f ← many 2#usize (some mods)
    ok (some f)
  | .ModifiedDeclaration mods _ ambient => do
    let f ← part.styled mods ambient
    ok (some f)
  | .ModifiedClassMember mods base => do
    let active ← part.class_style s raw base
    let f ← part.styled mods active
    ok (some f)
  | .TypeOfImport _ => ok (some ⟨18#usize, .Flag true⟩)
  | _ => part.inline_field s raw i slot

private theorem arena_node (d : Decoded src x i raw v) :
    x.parser.node i = ok (some raw) := by
  obtain ⟨_, eq, rfl⟩ := parser.file.result_of_spec (Parser.node_spec x.parser i)
  rw [eq, d.look]

private theorem owner_unroll (d : Decoded src x i raw v) (slot : Usize) :
    part.owner x.parser i slot =
      match ownerBase slot raw.kind with
      | none => ok (some i)
      | some base => if base ≥ i then ok none else part.owner x.parser base slot := by
  conv => lhs; rw [part.owner, part.owner_loop, arena_node d]
  simp only [Std.bind_ok]
  generalize raw.kind = tag
  cases tag <;> first | rfl | (simp only [ownerBase]; split_ifs <;> rfl)

theorem arena_unroll (d : Decoded src x i raw v) (slot : Usize) :
    part.arena x.parser i slot =
      match ownerBase slot raw.kind with
      | none => ownedField x.parser raw i slot raw.kind
      | some base => if base ≥ i then ok none else part.arena x.parser base slot := by
  conv => lhs; rw [part.arena, owner_unroll d slot]
  cases ownerBase slot raw.kind with
  | none =>
    simp only [Std.bind_ok, arena_node d]
    generalize raw.kind = tag
    cases tag <;> rfl
  | some base =>
    by_cases bad : base ≥ i <;> simp only [bad, ↓reduceIte, Std.bind_ok] <;> rfl

theorem Head.info (head : Head x i v) (d : Decoded src x i raw v) (amb : Bool) :
    part.arena_header x.parser i amb ⦃ r => ∃ h, r = some h ∧ HeaderRel h
      (if amb then Full.ambientModifier v else v) ⦄ := by
  rw [part.arena_header]
  step with Parser.node_spec x.parser i as ⟨entry, eq⟩
  rw [eq, d.look]
  apply WP.spec_bind (head raw.span none)
  rintro _ ⟨h, rfl, tag, span, flags⟩
  have range := (congrArg specSpan span).trans (decodeNode_span d.result).symm
  cases v
  cases amb
  · exact (WP.spec_ok _).mpr ⟨_, rfl, tag, range, flags⟩
  · exact (WP.spec_ok _).mpr ⟨_, rfl, tag, range,
      congrArg (fun f : Full.Flags => { f with ambient := true }) flags⟩

theorem Inline.ready (d : Decoded src x i raw v) (direct : Inline src x i raw v)
    (plain : forwarded raw.kind = false) : Ready src x i v := by
  constructor
  · intro span deny
    rw [part.underlying, part.underlying_loop]
    step with Parser.node_spec x.parser i as ⟨found, hf⟩
    rw [hf, d.look]
    generalize eq : raw.kind = k at plain ⊢
    have finish : (do
        let r ← part.direct_header raw
        match r with
        | none => ok none
        | some h => match deny with
          | none => ok (some { h with span })
          | some b => ok (some { h with span, flags := { h.flags with disallow_in := b } })
        ) ⦃ r => ∃ h, r = some h ∧ h.tag.view = v.kind ∧ h.span = span ∧
          h.flags.view = overrideIn v.flags deny ⦄ := by
      apply WP.spec_bind direct.head
      rintro _ ⟨h, rfl, tag, _, flags⟩
      cases deny with
      | none => exact (WP.spec_ok _).mpr ⟨_, rfl, tag, rfl, flags⟩
      | some b =>
        exact (WP.spec_ok _).mpr ⟨_, rfl, tag, rfl,
          congrArg (fun f : Full.Flags => { f with disallowIn := b }) flags⟩
    cases k <;> first | contradiction | exact finish
  · intro slot
    rw [arena_unroll d slot]
    generalize eq : raw.kind = k at plain ⊢
    cases k <;> first | contradiction | exact direct.slots slot

theorem Ready.arena (ready : Ready src x i v) (d : Decoded src x i raw v) :
    HeaderOk x (.Arena i) v ∧ FieldsOk src x (.Arena i) v := by
  constructor
  · rw [HeaderOk, header, SourceFile.state_spec, Std.bind_ok]
    exact ready.head.info d false
  · intro k
    rw [field, SourceFile.state_spec, Std.bind_ok]
    exact ready.rows k

theorem Ready.ambient (ready : Ready src x i v) (d : Decoded src x i raw v) :
    HeaderOk x (.Virtual i 1#usize) (Full.ambientModifier v) ∧
      FieldsOk src x (.Virtual i 1#usize) (Full.ambientModifier v) := by
  constructor
  · simp only [HeaderOk, header, SourceFile.state_spec, Std.bind_ok]
    exact ready.head.info d true
  · intro k
    have same : fields (Full.ambientModifier v) = fields v := by cases v; rfl
    simp only [field, SourceFile.state_spec, Std.bind_ok, same]
    exact ready.rows k

end seedbed_typescript.parser.full.check_view
