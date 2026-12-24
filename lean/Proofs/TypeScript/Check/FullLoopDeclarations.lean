import Spec.TypeScript.Full.CheckLoopField
import Proofs.TypeScript.Check.FullReference
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.loop_head

open Spec.TypeScript
open parser.full check_stack check_view source_file

structure Declarations.Rel (r : Declarations) (env : Full.CheckEnv)
    (xs : Option (List Full.Node)) : Prop where
  multiple : r.multiple.map specSpan = Full.LoopCheck.second env xs
  initialized : r.initialized.map specSpan = Full.LoopCheck.field false xs
  annotated : r.annotated.map specSpan = Full.LoopCheck.field true xs

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}

private theorem variable_eq (tag : Tag) : «variable» tag = ok (tag.view == .variableDeclarationList) := by
  cases tag <;> rfl

private theorem single_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (env : Full.CheckEnv) :
    single x h ⦃ r => r.Rel env (some [n]) ⦄ := by
  rw [single]
  apply WP.spec_bind (roles.read_spec (key := 4#usize) (role := "name") all node rfl)
  intro got hv
  have result (r : Declarations) (empty : r.multiple = none)
      (init : r.initialized.map specSpan = if (n.atRole "initializer").isSome then
        (n.atRole "name").map (·.span) else none)
      (annot : r.annotated.map specSpan = if (n.atRole "initializer").isNone &&
        (n.atRole "type").isSome then (n.atRole "name").map (·.span) else none) :
      r.Rel env (some [n]) :=
    ⟨by rw [empty]; rfl, init.trans (Full.LoopCheck.field_init n).symm,
      annot.trans (Full.LoopCheck.field_type n).symm⟩
  generalize n.atRole "name" = key at hv result
  cases hv with
  | none =>
    apply (WP.spec_ok _).mpr
    apply result _ rfl <;> simp [no_declarations]
  | some hdr =>
    apply WP.spec_bind (roles.first_spec (key := 7#usize) (role := "initializer") all node rfl)
    intro init found
    generalize n.atRole "initializer" = value at found result
    cases found with
    | some =>
      simp only [no_declarations, Std.bind_ok, core.option.Option.is_some, Option.isSome,
        ↓reduceIte]
      exact (WP.spec_ok _).mpr (result _ rfl (congrArg some hdr.span) rfl)
    | none =>
      simp only [core.option.Option.is_some, Option.isSome, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (roles.first_spec (key := 6#usize) (role := "type") all node rfl)
      intro ty observed
      generalize n.atRole "type" = answer at observed result
      cases observed with
      | none => exact (WP.spec_ok _).mpr (result _ rfl rfl rfl)
      | some =>
        simp only [no_declarations, Std.bind_ok, core.option.Option.is_some, Option.isSome,
          ↓reduceIte]
        exact (WP.spec_ok _).mpr (result _ rfl rfl (congrArg some hdr.span))

private theorem inspect_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind)
    (on : n.kind = .variableDeclarationList) :
    inspect src x h ⦃ r => r.Rel env (some (n.childrenAt "declarations")) ⦄ := by
  have locate (i : Usize) := children_spec (role := "declarations") (k := 0#usize) all node
    (by rw [on]; rfl) i
  rw [inspect]
  apply WP.spec_bind (locate 1#usize)
  intro second rel
  generalize n.childrenAt "declarations" = xs at rel locate ⊢
  rcases xs with _ | ⟨first, _ | ⟨other, rest⟩⟩
  · cases rel
    apply WP.spec_bind (locate 0#usize)
    intro got found
    cases found
    exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl⟩
  · cases rel
    apply WP.spec_bind (locate 0#usize)
    intro got found
    cases found with
    | some child => exact single_spec all child env
  · cases rel with
    | some child =>
      apply WP.spec_bind (all.header child)
      rintro _ ⟨info, rfl, hdr⟩
      apply WP.spec_bind (operand.token_at_spec src x info.span.start env bytes kind)
      intro hit eq
      have lo : info.span.start.val = other.span.start := congrArg Span.start hdr.span
      rw [lo] at eq
      rw [no_declarations, Std.bind_ok]
      exact (WP.spec_ok _).mpr ⟨eq, rfl, rfl⟩

theorem declarations_spec (all : Complete (specSource src) x) (owner : Full.Node)
    {init : Option Handle} (found : ChildView (specSource src) x init (Full.LoopCheck.initial owner))
    (env : Full.CheckEnv) (bytes : env.src = specSource src) (kind : x.source_kind.spec = env.kind) :
    declarations src x init ⦃ r => r.Rel env (Full.LoopCheck.declarations owner) ⦄ := by
  rw [declarations]
  generalize eq : Full.LoopCheck.initial owner = value at found
  cases found with
  | none =>
    rw [Full.LoopCheck.list_off eq]
    exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl⟩
  | @some _ n present =>
    rw [Full.LoopCheck.list_some eq]
    apply WP.spec_bind (all.header present)
    rintro _ ⟨info, rfl, hdr⟩
    simp only [variable_eq, hdr.tag, Std.bind_ok, beq_iff_eq]
    split
    next on => exact inspect_spec all present env bytes kind on
    next => exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl⟩

end seedbed_typescript.check.loop_head
