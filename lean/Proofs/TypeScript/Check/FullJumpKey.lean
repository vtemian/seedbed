import Proofs.TypeScript.Parser.FullKeyEqual
import Proofs.TypeScript.Parser.FullRoleSearch
import Proofs.TypeScript.Check.FullFlowBoundary
import Spec.TypeScript.Full.CheckJumpDuplicate
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.check.jump

open Spec.TypeScript
open parser.full check_stack check_view source_file

theorem labeled_eq (tag : Tag) : labeled tag = ok (tag.view == .labeledStatement) := by
  cases tag <;> rfl

theorem callable_eq (tag : Tag) : callable tag = ok tag.view.callable := by
  cases tag <;> rfl

theorem iteration_eq (tag : Tag) : iteration tag = ok tag.view.iteration := by
  cases tag <;> rfl

theorem switch_eq (tag : Tag) : switch tag = ok (tag.view == .switchStatement) := by
  cases tag <;> rfl

variable {src : Slice U8} {x : SourceFile} {h : Handle} {n : Full.Node}

theorem label_spec (all : Complete (specSource src) x) (node : At (specSource src) x h n) :
    roles.read x h 34#usize ⦃ r => roles.Viewed r (n.atRole "label") ⦄ :=
  roles.read_spec (key := 34#usize) all node rfl

theorem key_spec (src : Slice U8) (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) :
    key src x h ⦃ r => check_keys.Valid src r (Full.JumpCheck.key (specSource src) n) ⦄ := by
  rw [key, Full.JumpCheck.key]
  apply WP.spec_bind (label_spec all node)
  intro got hv
  generalize n.atRole "label" = id at hv ⊢
  cases hv with
  | none => exact (WP.spec_ok _).mpr .none
  | @some info v hdr =>
    rw [Option.bind_some, ← hdr.span]
    exact check_keys.read_spec src info.span .Scalar

theorem same_spec (all : Complete (specSource src) x)
    (node : At (specSource src) x h n) {label : Option check_keys.Key}
    {v : Option Full.JumpCheck.Name} (valid : check_keys.Valid src label v) :
    same src x h label ⦃ r =>
      r = Full.JumpCheck.matchesKey (specSource src) v n ⦄ := by
  rw [same]
  apply WP.spec_bind (key_spec src all node)
  intro k hk
  exact check_keys.present_equal_spec valid hk

end seedbed_typescript.check.jump
