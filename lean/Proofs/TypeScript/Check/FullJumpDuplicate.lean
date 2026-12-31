import Proofs.TypeScript.Check.FullJumpKey
import Proofs.TypeScript.Check.FullFlowThrow
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.jump

open Spec.TypeScript
open parser.full check_stack check_view source_file

variable {src : Slice U8} {x : SourceFile} {s : Stack} {fs : List Full.CheckCursor.Frame}
    {word : check_keys.Key} {text : Full.JumpCheck.Name}

private def boundary (blocks : Bool) (k : Full.Kind) : Bool :=
  if blocks then k.jumpBoundary else k.callable

private theorem label_boundary_eq (t : Tag) (blocks : Bool) :
    label_boundary t blocks = ok (boundary blocks t.view) := by
  cases blocks
  · exact callable_eq t
  · exact flow.is_boundary_eq t

def labelScope (blocks : Bool) (path : List Full.Ancestor) : List Full.Ancestor :=
  if blocks then path.takeWhile fun a => !a.parent.kind.jumpBoundary else path

private theorem active_step (src : Source) (word : Full.JumpCheck.Name) (blocks : Bool)
    (a : Full.Ancestor) (path : List Full.Ancestor) :
    Full.JumpCheck.activeLabel src word (labelScope blocks (a :: path)) =
      if boundary blocks a.parent.kind then false
      else if a.parent.kind == .labeledStatement && Full.JumpCheck.matchesKey src (some word) a.parent
        then true else Full.JumpCheck.activeLabel src word (labelScope blocks path) := by
  cases blocks with
  | false => exact Full.JumpCheck.active_step src word a path
  | true =>
    cases h : a.parent.kind.jumpBoundary with
    | true =>
      simp [labelScope, boundary, h]
      rfl
    | false =>
      have no : a.parent.kind.callable = false := (Bool.or_eq_false_iff.mp h).1
      simp [labelScope, boundary, h, Full.JumpCheck.active_step, no]

private theorem active_loop_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (i : Usize)
    (known : word.Reads src text) (blocks : Bool) :
    active_loop src x s word blocks i ⦃ r => r =
      Full.JumpCheck.activeLabel (specSource src) text
        (labelScope blocks ((Full.CheckCursor.path fs).drop i.val)) ⦄ := by
  rw [active_loop]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside, active_step]
    have atParent := path.ancestor i
    rw [List.getElem?_eq_getElem inside] at atParent
    apply WP.spec_bind atParent
    intro frame valid
    generalize (Full.CheckCursor.path fs)[i.val] = ancestor at valid ⊢
    obtain ⟨parent, role⟩ := ancestor
    cases valid with
    | some present _ =>
      apply WP.spec_bind (all.header present)
      rintro _ ⟨info, rfl, hdr⟩
      simp only [label_boundary_eq, labeled_eq, hdr.tag, Std.bind_ok]
      cases boundary blocks parent.kind with
      | true => exact (WP.spec_ok _).mpr rfl
      | false =>
        have more :
            (do let j ← i + 1#usize
                active_loop src x s word blocks j) ⦃ r => r =
              Full.JumpCheck.activeLabel (specSource src) text
                (labelScope blocks ((Full.CheckCursor.path fs).drop (i.val + 1))) ⦄ := by
          step as ⟨j, hj⟩
          rw [← hj]
          exact active_loop_spec all path j known blocks
        cases parent.kind == .labeledStatement with
        | false => exact more
        | true =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and]
          apply WP.spec_bind (same_spec all present (.some known))
          intro found eq
          rw [← eq]
          cases found with
          | true => exact (WP.spec_ok _).mpr rfl
          | false => exact more
  next =>
    rw [List.drop_eq_nil_of_le (by scalar_tac)]
    cases blocks <;> exact (WP.spec_ok _).mpr rfl
termination_by (Full.CheckCursor.path fs).length - i.val
decreasing_by scalar_decr_tac

private theorem active_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (known : word.Reads src text) (blocks : Bool) :
    active src x s word blocks ⦃ r => r = Full.JumpCheck.activeLabel (specSource src) text
      (labelScope blocks (Full.CheckCursor.path fs)) ⦄ := by
  have found := active_loop_spec all path 0#usize known blocks
  rw [show (0#usize).val = 0 from rfl, List.drop_zero] at found
  exact found

theorem duplicate_in_scope_spec (src : Slice U8) (all : Complete (specSource src) x)
    {h : Handle} {n : Full.Node} (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) (blocks : Bool) :
    duplicate_in_scope src x h s blocks ⦃ r => r.map specSpan =
      Full.JumpCheck.duplicate.run env ⟨n, labelScope blocks (Full.CheckCursor.path fs)⟩ ⦄ := by
  rw [duplicate_in_scope, Full.JumpCheck.duplicate_run]
  apply WP.spec_bind (all.header node)
  rintro _ ⟨info, rfl, hdr⟩
  simp only [labeled_eq, hdr.tag, flow.ambient_eq hdr, Std.bind_ok,
    Full.JumpCheck.declaring, bytes]
  cases n.kind == .labeledStatement with
  | false => exact (WP.spec_ok _).mpr rfl
  | true =>
    cases n.flags.ambient with
    | true => exact (WP.spec_ok _).mpr rfl
    | false =>
      simp only [Bool.true_and, Bool.not_false, ↓reduceIte]
      apply WP.spec_bind (key_spec src all node)
      intro spelling read
      generalize Full.JumpCheck.key (specSource src) n = nameValue at read ⊢
      cases read with
      | none => exact (WP.spec_ok _).mpr rfl
      | some good =>
        apply WP.spec_bind (active_spec all path good blocks)
        intro duplicate eq
        rw [Option.bind_some, ← eq]
        cases duplicate with
        | false => exact (WP.spec_ok _).mpr rfl
        | true =>
          simp only [↓reduceIte]
          apply WP.spec_bind (label_spec all node)
          intro selected label
          generalize n.atRole "label" = id at label ⊢
          cases label with
          | none => exact (WP.spec_ok _).mpr rfl
          | some valid => exact (WP.spec_ok _).mpr (congrArg some valid.span)

theorem duplicate_spec (src : Slice U8) (all : Complete (specSource src) x)
    {h : Handle} {n : Full.Node} (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) :
    duplicate src x h s ⦃ r => r.map specSpan =
      Full.JumpCheck.duplicate.run env ⟨n, Full.CheckCursor.path fs⟩ ⦄ :=
  duplicate_in_scope_spec src all node path env bytes false

end seedbed_typescript.check.jump
