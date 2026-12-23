import Proofs.TypeScript.Parser.DriverAccessorFinish
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.accessor_signature

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {ctx : Initial.Context} {kw : Token}
  {tail : Tail} {n : Full.Node} {types : Option Full.Delimited} {ps : Full.Delimited}
  {first : Initial.Derivation} {pos : Usize} {ty : Option full.NodeId} {v : Option Full.Node}

abbrev resultAt (src : Slice U8) (l : Lead) (ctx : Initial.Context) (kw : Token)
    (n : Full.Node) (types : Option Full.Delimited) (ps : Full.Delimited) (pos : Nat)
    (first : Initial.Derivation) :=
  Full.accessorStage l.keyword.stop.val first
    (Full.accessorReturn (specSource src) ctx pos (calls src l))
    (fun ty => endAt src l ctx kw (n, types, ps, ty))

private theorem after_result_spec (h : Ready src s t tail.head.key.lead ctx kw tail.pos first)
    (valid : tail.Valid (specSource src) t n types ps) (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.CursorValue (specSource src) tail.pos.val) t r u
      (calls src tail.head.key.lead .signature_return ctx tail.pos.val)) :
    let l := tail.head.key.lead
    after_result src u tail r ⦃ next out => delivers src s l
      (Full.accessorStage l.keyword.stop.val first
        (Initial.optReply tail.pos.val (calls src l .signature_return ctx tail.pos.val))
        (fun ty => endAt src l ctx kw (n, types, ps, ty))) next out ⦄ := by
  dsimp only
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  have current := valid.grow more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_result, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [post.2, Initial.optReply, Full.accessorStage_pure]
        exact finish_spec (ty := none) (v := none) (h.move more post.1) current rfl
      all_goals
        simp only [after_result, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨value, _, tr, hit, rel, tokens⟩ := post
    obtain ⟨item, unpacked, read⟩ := cursor.unpack_spec rel (Initial.run_hit_le hit)
    have resolved : full.resolveOptional (full.decode (specSource src) u.nodes.val)
        (some item.node.id) = some (some value) :=
      Option.map_eq_some_iff.mpr ⟨value, read.node_rel.2.2, rfl⟩
    have ready := h.push (tr := tr) (stop := item.stop) more (read.lo.trans read.gap) tokens
    rw [hit, read.end_eq, Initial.optReply]
    simp only [after_result, unpacked, Std.bind_ok, Full.accessorStage, Initial.cutReply]
    exact finish_spec ready current resolved

theorem result_spec (h : Ready src s t tail.head.key.lead ctx kw tail.pos first)
    (valid : tail.Valid (specSource src) t n types ps) :
    result src t tail ⦃ next u => delivers src s tail.head.key.lead
      (resultAt src tail.head.key.lead ctx kw n types ps tail.pos.val first) next u ⦄ := by
  rw [result, resultAt, Full.accessorReturn]
  apply WP.spec_bind (scanner.scan_correct src tail.pos .Normal t.mode)
  intro item hs
  simp only [specGoal, ← h.mode] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    simp only [specScan, kind_ne, Std.bind_ok,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Colon = .colon by rfl]
    by_cases colon : specTokenKind x.kind = .colon
    case neg =>
      simp only [ite_eq_right colon, ↓reduceIte, Initial.optReply, Full.accessorStage_pure]
      exact finish_spec (ty := none) (v := none) h valid rfl
    simp only [ite_eq_left colon, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    let q := {tail.head.key.lead.q with pos := tail.pos}
    apply Delivers.call (Nat.lt_succ_self _)
      (h.children.cursorNode (q := q) .SignatureReturn rfl h.mode h.context h.ext.2.1)
    intro r u post
    simp only [driver.resume, resume_signature, resume]
    exact after_result_spec h valid u r post

end seedbed_typescript.parser.driver.accessor_signature
