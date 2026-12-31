import Proofs.CSS.Action
import Proofs.CSS.Storage
open Aeneas Aeneas.Std Result

namespace seedbed_css.parser.CssBuild

private theorem end_pair (s : CssBuild) (stop : Usize) (block : Bool)
    (h : Valid s) (room : s.view.count ≤ Usize.max) :
    (do
      let u ← end_mark s stop false
      end_mark u stop block) ⦃ r => Valid r ∧
        r.view = (s.view.endMark stop.val false).endMark stop.val block ⦄ := by
  step with end_mark_spec s stop false h room as ⟨u, hu, eq⟩
  rw [← eq]
  exact end_mark_spec u stop block hu (by simpa only [eq, Spec.CSS.Build.count_endMark])

@[step]
theorem finish_item_spec (s : CssBuild) (stop : Usize) (h : Valid s)
    (room : s.view.count ≤ Usize.max) :
    finish_item s stop ⦃ r => Valid r ∧ r.view = s.view.finishItem stop.val ⦄ := by
  unfold finish_item Spec.CSS.Build.finishItem
  step with at_depth_spec s 0#usize h as ⟨top, ht⟩
  change specBranch top = s.view.atDepth 0 at ht
  rw [← ht]
  cases top <;> first
    | exact (WP.spec_ok _).mpr ⟨h, rfl⟩
    | exact end_mark_spec s stop false h room
    | exact end_pair s stop false h room

@[step]
theorem shift_spec (s : CssBuild) (t : token.Token) (h : Valid s)
    (room : s.view.count + 2 ≤ Usize.max) :
    shift s t ⦃ r => Valid r ∧ r.view = s.view.shift (specToken t) ⦄ := by
  unfold shift Spec.CSS.Build.shift
  step with at_depth_spec s 0#usize h as ⟨top, ht⟩
  step as ⟨group, hg⟩
  change specBranch top = s.view.atDepth 0 at ht
  rw [← ht, show (specToken t).kind = specKind t.kind by rfl, ← hg]
  cases group with
  | none =>
    simp only [Option.map_none, Std.bind_ok]
    exact leaf_spec s t h (by scalar_tac)
  | some k =>
    step with begin_mark_spec s k t.start h (by scalar_tac) as ⟨u, hu, eq⟩
    apply WP.spec_mono (leaf_spec u t hu (by rw [eq, Spec.CSS.Build.count_beginMark]; exact room))
    rintro r ⟨hr, er⟩
    exact ⟨hr, er.trans (by rw [eq]; rfl)⟩

private theorem leaf_close (s : CssBuild) (t : token.Token) (h : Valid s)
    (room : s.view.count < Usize.max) :
    (do
      let u ← leaf s t
      end_mark u t.stop false) ⦃ r => Valid r ∧
        r.view = (s.view.leaf (specToken t)).endMark t.stop.val false ⦄ := by
  step with leaf_spec s t h room as ⟨u, hu, eq⟩
  rw [← eq]
  exact end_mark_spec u t.stop false hu (by rw [eq, Spec.CSS.Build.count_leaf]; exact room)

@[step]
theorem act_spec (s : CssBuild) (src : Slice U8) (ts : Slice token.Token)
    (table : links.CssLinks) (i : Usize) (h : Valid s) (room : s.view.count + 3 ≤ Usize.max)
    (live : i.val < ts.length) :
    act s src ts table i ⦃ r => Valid r ∧
      r.view = s.view.act (specSource src) (ts.val.map specToken)
        (specLinks table) i.val (specToken ts.val[i.val]) ⦄ := by
  unfold act Spec.CSS.Build.act
  step as ⟨t, ht⟩
  step with at_depth_spec s 0#usize h as ⟨top, htop⟩
  step with at_depth_spec s 1#usize h as ⟨parent, hp⟩
  step as ⟨a, ha⟩
  change specBranch top = s.view.atDepth 0 at htop
  change specBranch parent = s.view.atDepth 1 at hp
  rw [← ht, ← htop, ← hp, show (specToken t).kind = specKind t.kind by rfl, ← ha]
  have space : s.view.count < Usize.max := by scalar_tac
  cases a with
  | Shift => exact shift_spec s t h (by scalar_tac)
  | Close | EndAtRule => exact leaf_close s t h space
  | CloseBlock =>
    step with finish_item_spec s t.start h space.le as ⟨u, hu, eu⟩
    step with leaf_spec u t hu (by simpa only [eu, Spec.CSS.Build.count_finishItem])
      as ⟨v, hv, ev⟩
    apply WP.spec_mono (end_pair v t.stop true hv (by
      rw [ev, eu, Spec.CSS.Build.count_leaf, Spec.CSS.Build.count_finishItem]; exact space))
    rintro r ⟨hr, er⟩
    exact ⟨hr, er.trans (by rw [ev, eu]; rfl)⟩
  | Separator =>
    step with finish_item_spec s t.start h space.le as ⟨u, hu, eu⟩
    apply WP.spec_mono (leaf_spec u t hu (by simpa only [eu, Spec.CSS.Build.count_finishItem]))
    rintro r ⟨hr, er⟩
    exact ⟨hr, er.trans (by rw [eu]; rfl)⟩
  | Value =>
    step with leaf_spec s t h space as ⟨u, hu, eu⟩
    apply WP.spec_mono (begin_mark_spec u .Value t.stop hu (by
      rw [eu, Spec.CSS.Build.count_leaf]; scalar_tac))
    rintro r ⟨hr, er⟩
    exact ⟨hr, er.trans (by rw [eu]; rfl)⟩
  | Priority =>
    step as ⟨b, hb⟩
    simp only [specAction, Spec.CSS.Build.perform, ← hb]
    split
    · step with end_mark_spec s t.start false h space.le as ⟨u, hu, eu⟩
      step with begin_mark_spec u .Important t.start hu (by
        rw [eu, Spec.CSS.Build.count_endMark]; exact space) as ⟨v, hv, ev⟩
      apply WP.spec_mono (leaf_spec v t hv (by
        rw [ev, eu, Spec.CSS.Build.count_beginMark, Spec.CSS.Build.count_endMark]; scalar_tac))
      rintro r ⟨hr, er⟩
      exact ⟨hr, er.trans (by rw [ev, eu]; rfl)⟩
    · rw [Std.bind_ok]
      exact leaf_spec s t h space
  | Start =>
    step as ⟨nested, hn⟩
    step as ⟨k, hk⟩
    step with begin_mark_spec s k t.start h space as ⟨u, hu, eu⟩
    apply WP.spec_mono (shift_spec u t hu (by rw [eu, Spec.CSS.Build.count_beginMark]; exact room))
    rintro r ⟨hr, er⟩
    exact ⟨hr, er.trans (by rw [eu, hk, hn, htop]; rfl)⟩

theorem act_step (s : CssBuild) (src : Slice U8) (ts : Slice token.Token)
    (table : links.CssLinks) (i : Usize) (h : Valid s) (room : s.view.count + 3 ≤ Usize.max)
    (live : i.val < ts.length) {p : Nat} (ready : s.view.Ready src.length p)
    (adv : (specToken ts.val[i.val]).Advances src.length p) :
    act s src ts table i ⦃ r =>
      let t := specToken ts.val[i.val]
      Valid r ∧ r.view.Ready src.length t.stop ∧ r.view.tokens = s.view.tokens ++ [t] ∧
        r.view.count ≤ s.view.count + 3 ⦄ := by
  apply WP.spec_mono (act_spec s src ts table i h room live)
  rintro r ⟨hr, er⟩
  rw [er]
  exact ⟨hr, ready.act adv _ _ _ _, Spec.CSS.Build.tokens_act _ _ _ _ _ _,
    Spec.CSS.Build.count_act _ _ _ _ _ _⟩

end seedbed_css.parser.CssBuild
