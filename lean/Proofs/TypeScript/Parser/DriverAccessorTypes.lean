import Proofs.TypeScript.Parser.DriverAccessorParameters
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.accessor_signature

open Spec.TypeScript

abbrev typesAt (src : reader.Input) (l : Lead) (ctx : Initial.Context) (kw : Token)
    (n : Full.Node) (pos : Nat) (first : Initial.Derivation) :=
  Full.accessorStage l.keyword.stop.val first
    (Initial.optReply pos (calls src l .type_parameters ctx pos))
    (parametersAt src l ctx kw n)

variable {src : reader.Input} {s t : full.Parser} {ctx : Initial.Context} {kw : Token}
  {key : Key} {n : Full.Node} {first : Initial.Derivation}

theorem after_types_spec [src.Fresh] (h : Ready src s t key.lead ctx kw key.stop first)
    (hn : full.Means src.spec t key.id n) (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.DelimitedValue src.spec) t r u
      (calls src key.lead .type_parameters ctx key.stop.val)) :
    after_types src u key r ⦃ next out => delivers src s key.lead
      (typesAt src key.lead ctx kw n key.stop.val first) next out ⦄ := by
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  have current := hn.grow more.2.2.1
  rw [typesAt]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_types, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [post.2, Initial.optReply, Full.accessorStage_pure]
        simp only [after_types]
        apply WP.spec_bind (parameters_spec (head := ⟨key, none⟩) (types := none)
          (h.move more post.1) current rfl)
        intro k ok
        rw [WP.spec_ok]
        exact ok
      all_goals
        simp only [after_types, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨ts, _, tr, hit, ⟨span, items, rfl, rel⟩, seen⟩ := post
    have ready := h.push (tr := tr) (stop := span.stop) more
      ((Full.Read.run_hit_le hit).trans rel.cursor.le) seen
    rw [hit, rel.cursor]
    simp only [after_types, Initial.optReply, Full.accessorStage, Initial.cutReply]
    apply WP.spec_bind (parameters_spec (head := ⟨key, some items⟩) (types := some ts)
      ready current (Option.map_eq_some_iff.mpr ⟨ts.items, rel.inner.2, rfl⟩))
    intro k ok
    rw [WP.spec_ok]
    exact ok

theorem after_name_spec [src.Fresh] {l : Lead} (h : Ready src s t l ctx kw l.keyword.stop first)
    (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.NodeValue src.spec) t r u
      (calls src l .property_name ctx l.keyword.stop.val)) :
    after_name u l r ⦃ next out => delivers src s l
      (Full.accessorStage l.keyword.stop.val first (calls src l .property_name ctx l.keyword.stop.val)
        (typesAt src l ctx kw)) next out ⦄ := by
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_name, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e <;> simp only [after_name, failed, Std.bind_ok, WP.spec_ok] <;>
        apply Delivers.done <;> refine ⟨grow, ?_⟩
      case Miss => rw [post.2]; rfl
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨«name», _, tr, hit, ⟨item, rfl, rel⟩, seen⟩ := post
    have ready := h.push (tr := tr) (stop := item.span.stop) more
      ((Full.Read.run_hit_le hit).trans rel.1.le) seen
    rw [hit, rel.1]
    simp only [after_name, WP.spec_ok, Full.accessorStage, Initial.cutReply]
    let q := {l.q with pos := item.span.stop}
    apply Delivers.call (Nat.lt_succ_self _)
      (h.children u q (.Delimited .TypeParameters) ctx rfl ready.mode h.context more.2.1)
    intro reply out result
    simp only [driver.resume, resume_signature, resume]
    exact after_types_spec (key := ⟨l, item.id, item.span.stop⟩) ready rel.2.2 out reply result

end seedbed_typescript.parser.driver.accessor_signature
