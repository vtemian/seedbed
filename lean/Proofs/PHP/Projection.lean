import SeedbedPHP.Funs
import Spec.PHP.Full.Projection
open Aeneas Aeneas.Std Result

namespace seedbed_php

open Spec.PHP.Full

private def entry (b : U8) : Option Nat :=
  if b = core.num.U8.MAX then none else some b.val

private theorem projected_table :
    projection.PROJECTED.val.map entry = (List.range 413).map projectKind := by
  decide +kernel

private theorem projected_at (i : Nat) (lt : i < 413) :
    projection.PROJECTED.val[i]?.map entry = some (projectKind i) := by
  have h := congrArg (fun xs => xs[i]?) projected_table
  simpa [lt] using h

@[step]
theorem project_kind_spec (kind : U16) :
    project_kind kind ⦃ r => r.map (·.val) = projectKind kind.val ⦄ := by
  unfold project_kind
  split
  · have ge : ¬kind.val < 413 := by scalar_tac
    rw [WP.spec_ok, projectKind, ite_eq_right ge]
    rfl
  · have lt : kind.val < 413 := by scalar_tac
    obtain ⟨symbol, lookup, value⟩ := Option.map_eq_some_iff.mp (projected_at kind.val lt)
    simp only [lift, bind_ok, Array.index_usize, Array.getElem?_Usize_eq,
      core.convert.num.FromUsizeU16.from_val_eq, lookup]
    rw [← value]
    split <;> simp_all only [WP.spec_ok, entry, ite_true, ite_false, Option.map_none, Option.map_some]

end seedbed_php
