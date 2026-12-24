import Proofs.TypeScript.Check.FullJumpKey
import Proofs.TypeScript.Check.FullFlowThrow
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.jump

open Spec.TypeScript
open parser.full check_stack check_view source_file

variable {src : Slice U8} {x : SourceFile} {s : Stack} {fs : List Full.CheckCursor.Frame}
    {word : check_keys.Key} {text : Full.JumpCheck.Name}

private theorem active_loop_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (i : Usize)
    (known : word.Reads src text) :
    active_loop src x s word i ⦃ r => r =
      Full.JumpCheck.activeLabel (specSource src) text
        ((Full.CheckCursor.path fs).drop i.val) ⦄ := by
  rw [active_loop]
  apply WP.spec_bind path.depth
  intro size bound
  split
  next =>
    have inside : i.val < (Full.CheckCursor.path fs).length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside, Full.JumpCheck.active_step]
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
      simp only [callable_eq, labeled_eq, hdr.tag, Std.bind_ok]
      cases parent.kind.callable with
      | true => exact (WP.spec_ok _).mpr rfl
      | false =>
        have more :
            (do let j ← i + 1#usize
                active_loop src x s word j) ⦃ r => r =
              Full.JumpCheck.activeLabel (specSource src) text
                ((Full.CheckCursor.path fs).drop (i.val + 1)) ⦄ := by
          step as ⟨j, hj⟩
          rw [← hj]
          exact active_loop_spec all path j known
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
    exact (WP.spec_ok _).mpr rfl
termination_by (Full.CheckCursor.path fs).length - i.val
decreasing_by scalar_decr_tac

private theorem active_spec (all : Complete (specSource src) x)
    (path : (projection (specSource src) x).Path s fs) (known : word.Reads src text) :
    active src x s word ⦃ r =>
      r = Full.JumpCheck.activeLabel (specSource src) text (Full.CheckCursor.path fs) ⦄ := by
  have found := active_loop_spec all path 0#usize known
  rw [show (0#usize).val = 0 from rfl, List.drop_zero] at found
  exact found

theorem duplicate_spec (src : Slice U8) (all : Complete (specSource src) x)
    {h : Handle} {n : Full.Node} (node : At (specSource src) x h n)
    (path : (projection (specSource src) x).Path s fs) (env : Full.CheckEnv)
    (bytes : env.src = specSource src) :
    duplicate src x h s ⦃ r => r.map specSpan =
      Full.JumpCheck.duplicate.run env ⟨n, Full.CheckCursor.path fs⟩ ⦄ := by
  rw [duplicate, Full.JumpCheck.duplicate_run]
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
        apply WP.spec_bind (active_spec all path good)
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

end seedbed_typescript.check.jump
