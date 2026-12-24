import Proofs.TypeScript.Tree.Enter
import Proofs.TypeScript.Tree.Top
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.tree.walk.Walk

open children Spec.TypeScript seedbed_typescript.parser

inductive Pending (src : Source) (a : Arena) : List Children → List Initial.Event → Prop
  | nil : Pending src a [] []
  | cons {c cs xs es n}
      (parent : Means src a c.parent n)
      (cursor : Children.Cursor src a c xs)
      (bound : cs.length + c.parent.val < Usize.max)
      (tail : Pending src a cs es) :
      Pending src a (c :: cs) (xs.flatMap Initial.Node.events ++ .leave n :: es)

def Ready (src : Source) (a : Arena) (w : Walk) (es : List Initial.Event) : Prop :=
  Fits w ∧ match w.start with
    | some p => w.live.val = 0 ∧ ∃ n, Means src a p n ∧ es = n.events
    | none => Pending src a w.frames es

def Step (src : Source) (a : Arena) (es : List Initial.Event)
    (r : core.result.Result (Option Event) WalkError) (w : Walk) : Prop :=
  match es with
  | [] => r = .Ok none ∧ Ready src a w []
  | .enter n :: rest => ∃ j, r = .Ok (some (.Enter j)) ∧ Means src a j n ∧ Ready src a w rest
  | .leave n :: rest => ∃ j, r = .Ok (some (.Leave j)) ∧ Means src a j n ∧ Ready src a w rest

variable {src : Source} {a : Arena} {w : Walk} {es : List Initial.Event}
  {p : NodeId} {v : Initial.Node}

theorem walk_from_root_spec (h : Means src a p v) :
    from_root p ⦃ out => Ready src a out v.events ⦄ := by
  unfold from_root
  rw [WP.spec_ok]
  exact ⟨by simp [Fits], rfl, v, h, rfl⟩

private theorem enter_ready (h : Means src a p v) (hw : Fits w) (hs : w.start = none)
    (hb : w.live.val + p.val < Usize.max) (hp : Pending src a w.frames es) :
    enter w p ⦃ e out => e = .Enter p ∧
      Ready src a out (v.kind.children.flatMap Initial.Node.events ++ .leave v :: es) ⦄ := by
  apply WP.spec_mono (enter_spec h w hw (by scalar_tac))
  rintro ⟨e, out⟩ ⟨he, hstart, fit, c, hc, hparent, cursor⟩
  refine ⟨he, fit, ?_⟩
  rw [hstart, hs, hc]
  exact Pending.cons (by rw [hparent]; exact h) cursor
    (by rw [frames_length hw, hparent]; exact hb) hp

private theorem started (hw : Fits w) (hs : w.start = none) (hp : Pending src a w.frames es) :
    Walk.next w a ⦃ r out => Step src a es r out ⦄ := by
  unfold Walk.next
  rw [hs]
  have hl := frames_length hw
  generalize he : w.frames = fs at hp hl
  cases hp with
  | nil =>
    have hz : w.live = 0#usize := UScalar.eq_of_val_eq hl.symm
    rw [hz]
    simp only [↓reduceIte, WP.spec_ok]
    exact ⟨rfl, hw, by rw [hs, he]; exact Pending.nil⟩
  | @cons c cs xs es n hm hc hb ht =>
    rw [List.length_cons] at hl
    have hn : w.live ≠ 0#usize := by scalar_tac
    simp only [ite_eq_right hn]
    step as ⟨i, hi⟩
    obtain ⟨hidx, htop, hv, hrest, hreplace⟩ := top_spec hw he (i := i) (by scalar_tac)
    step as ⟨f, hf⟩
    rw [List.getElem?_eq_getElem hidx] at htop
    rw [hf, Option.some.inj htop]
    step with Children.children_next_spec hc as ⟨r, d, hadv⟩
    obtain ⟨hparent, hd⟩ := hadv
    cases xs with
    | nil =>
      obtain ⟨rfl, _⟩ := hd
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok,
        List.flatMap_nil, List.nil_append, Step]
      exact ⟨d.parent, rfl, by rw [hparent]; exact hm, hv,
        by rw [← hrest] at ht; exact ht⟩
    | cons x xs =>
      obtain ⟨j, rfl, hj, hjx, hcursor⟩ := hd
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      step as ⟨_, back, _, hback⟩
      subst hback
      obtain ⟨fit, hf⟩ := hreplace d
      have hp : Pending src a (frames {w with path := w.path.set i d})
          (xs.flatMap Initial.Node.events ++ .leave n :: es) := by
        rw [hf]
        exact .cons (by rw [hparent]; exact hm) hcursor (by rw [hparent]; exact hb) ht
      step with enter_ready (w := {w with start := none, path := w.path.set i d})
        hjx fit rfl (by dsimp only; scalar_tac) hp as ⟨e, out, hevent, hready⟩
      simp only [List.flatMap_cons, x.events_eq, List.cons_append, List.append_assoc,
        List.nil_append]
      exact ⟨j, by rw [hevent], hjx, hready⟩

theorem walk_next_spec (h : Ready src a w es) :
    Walk.next w a ⦃ r out => Step src a es r out ⦄ := by
  obtain ⟨hw, h⟩ := h
  cases hs : w.start with
  | none => exact started hw hs (by simpa only [hs] using h)
  | some root =>
    rw [hs] at h
    obtain ⟨hz, n, hm, rfl⟩ := h
    unfold Walk.next
    rw [hs]
    step with Means.read hm as ⟨o, node, ho, _⟩
    simp [ho]
    have hl := hm.lt
    have hp : Pending src a (frames {w with start := none}) [] := by
      simp [frames, hz, Pending.nil]
    step with enter_ready (w := {w with start := none}) hm hw rfl
      (by dsimp only; scalar_tac) hp as ⟨e, out, he, hr⟩
    rw [n.events_eq]
    exact ⟨root, by rw [he], hm, hr⟩

end seedbed_typescript.tree.walk.Walk
