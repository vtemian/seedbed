import Proofs.TypeScript.Parser.FullSignalAppend
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file_module

open Spec.TypeScript
open Spec.TypeScript.Full.FileSignal hiding Flow Row Tag inspect select

variable {src : Source} {s : Parser} {t : Table} {kind : Spec.TypeScript.FileKind}

private theorem choose_steps (xs : Slice file.FirstElement) (a : Accumulator) (i : Usize)
    (seen : Scanned src s t) (len : a.candidates.val.length = i.val)
    {es : List (Full.FirstElement src kind)} (eq : file.Entries src s (xs.val.drop i.val) es) :
    choose_loop t xs a i ⦃ b => b.view src s = (a.view src s).append (selectFirst es) ⦄ := by
  unfold choose_loop
  simp only []
  split
  · have hi : i.val < xs.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi] at eq
    cases eq with
    | @cons _ e _ es hv tail =>
      have room : a.candidates.val.length < Usize.max := by scalar_tac
      step as ⟨x, hx⟩
      rw [hx]
      step with append_spec a _ e seen hv room as ⟨b, hb, more⟩
      step as ⟨j, hj⟩
      have size : b.candidates.val.length = j.val := more.trans (by rw [len, hj])
      rw [← hj] at tail
      apply WP.spec_mono (choose_steps xs b j seen size tail)
      intro c hc
      rw [hc, hb, Full.FileSignal.Choice.append_assoc, ← selectFirst_append]
      rfl
  · rw [List.drop_eq_nil_of_le (by scalar_tac)] at eq
    cases eq
    rw [WP.spec_ok]
    exact (Full.FileSignal.Choice.append_empty _).symm
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

theorem choose_spec (xs : Slice file.FirstElement) (seen : Scanned src s t)
    {es : List (Full.FirstElement src kind)} (eq : file.Entries src s xs.val es) :
    choose t xs ⦃ a => a.view src s = selectFirst es ⦄ :=
  choose_steps xs ⟨none, none, false, alloc.vec.Vec.new Bool⟩ 0#usize seen rfl eq

structure Selection.Valid {src : Source} {kind : Spec.TypeScript.FileKind} (s : Parser)
    (x : Selection) (first : List (Full.FirstElement src kind)) : Prop where
  indicator : resolveOptional (decode src s.nodes.val) x.indicator =
    some (Full.fileModuleIndicator src (first.map fun e => e.item.node))
  possible : x.possible = first.any Full.FirstElement.possible
  candidates : x.candidates.val = first.map (fun e => e.mark.candidate)

theorem Selection.Valid.isSome {x : Selection} {es : List (Full.FirstElement src kind)}
    (h : x.Valid s es) : x.indicator.isSome =
      (Full.fileModuleIndicator src (es.map fun e => e.item.node)).isSome :=
  optional_present h.indicator

theorem resolves {out : full.Table} {i : Option NodeId} {v : Option Full.Node}
    (eq : i.map (resolve out) = v.map some) : resolveOptional out i = some v := by
  cases i with
  | none => cases v <;> first | rfl | cases eq
  | some i =>
    cases v with
    | none => cases eq
    | some v =>
      have hit : resolve out i = some v := Option.some.inj eq
      rw [resolveOptional, hit]
      rfl

theorem finish_choice (a : Accumulator) {es : List (Full.FirstElement src kind)}
    (eq : a.view src s = selectFirst es) :
    Selection.Valid s ⟨a.direct <|> a.meta, a.possible, a.candidates⟩ es := by
  constructor
  · apply resolves
    dsimp only
    rw [view_first]
    exact (congrArg Full.FileSignal.Choice.indicator eq).trans (selectFirst_indicator es)
  · exact congrArg Full.FileSignal.Choice.possible eq
  · exact congrArg Full.FileSignal.Choice.candidates eq

end seedbed_typescript.parser.full.file_module
