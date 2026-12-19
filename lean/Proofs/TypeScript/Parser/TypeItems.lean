import Proofs.TypeScript.Parser.CommaType
import Proofs.TypeScript.Parser.Items
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.types

open Spec.TypeScript Spec.TypeScript.Initial

private def finishItems (start : Usize)
    (result : Parser × alloc.vec.Vec tree.NodeId × Usize × Usize × error.ParseError) :
    Computation tree.Items := do
  let (s, ids, stop, saved, e) := result
  match e with
  | .Miss =>
    let log ← s.log.rewind saved
    ok (.Ok ⟨⟨start, stop⟩, ids, false⟩, { s with log })
  | .Lexical _ => ok (.Err e, s)
  | .SyntaxError _ => ok (.Err e, s)
  | .Exhausted => ok (.Err .Exhausted, s)
  | .TooLarge => ok (.Err .TooLarge, s)

private theorem collected_next {step : Nat → Reply (Token × Node)} {pos q : Nat}
    {x : Token × Node} {tr : Derivation} (start : Nat) (done : List Node) (n : Nat)
    (h : step pos = .hit x q tr) (hp : pos < q) :
    collected start done (gather step pos (n + 1)) =
      bindReply (.hit () q tr) (fun _ _ =>
        collected start (done ++ [x.2]) (gather step q n)) := by
  rw [gather, h]
  cases he : gather step q n <;>
    simp [collected, bindReply, he, Nat.not_le.mpr hp, Derivation.append]

private theorem type_items_loop_spec (src : Slice U8) (depth start : Usize)
    (ih : TypeSpec src depth) (n : Nat) (s : Parser) (ids : alloc.vec.Vec tree.NodeId)
    (item : Parsed) (done : List Node) (v : Node) (hv : s.log.Valid)
    (hlo : start.val ≤ item.span.stop.val) (hhi : item.span.stop.val ≤ (specSource src).length)
    (hn : (specSource src).length - item.span.stop.val < n)
    (hlen : ids.val.length < item.span.stop.val)
    (hids : Resolved (specSource src) s.arena ids.val done)
    (hv' : Means (specSource src) s.arena item.id v) :
    type_items_loop src s depth ids item ⦃ result =>
      finishItems start result ⦃ r out =>
        Post false (fun xs => xs.span.stop.val) (ItemsRel (specSource src)) s r out
          (collected start.val (done ++ [v])
            (gather (commaTypeReply (specSource src) ⟨specMode s.mode⟩ depth.val)
              item.span.stop.val n)) ⦄ ⦄ := by
  induction n generalizing s ids item done v with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n more =>
    unfold type_items_loop
    step with alloc.vec.Vec.push_spec ids item.id (by scalar_tac) as ⟨ids', hid⟩
    have hvalues : Resolved (specSource src) s.arena ids'.val (done ++ [v]) := by
      rw [hid]
      exact hids.push hv'
    step as ⟨saved, hs⟩
    subst saved
    step with comma_type_spec src s item.span.stop depth hv ih as ⟨r, t, hp⟩
    obtain ⟨hm, vt, ha, hl, hr⟩ := hp
    cases r with
    | Err e =>
      cases e with
      | Miss =>
        simp only [WP.spec_ok, finishItems, gather, hr.2]
        step with trace.Trace.rollback hv vt hl as ⟨log, ho, _, ht⟩
        have hx := hvalues.grow (b := t.arena) ha
        refine ⟨hm, ho, ha, by simp [ht], _, {}, rfl, ?_, by simp [ht]⟩
        simp [ItemsRel, decodeItems, specSpan, hlo, hhi, hx]
      | TooLarge =>
        simp [finishItems]
        exact ⟨hm, vt, ha, hl, hr⟩
      | Lexical _ | SyntaxError _ | Exhausted =>
        simp [finishItems]
        exact ⟨hm, vt, ha, hl, by rw [gather, hr]; rfl⟩
    | Ok next =>
      obtain ⟨x, tr, he, ⟨hx, hlt, hupper⟩, ht⟩ := hr
      rw [collected_next _ _ n he hlt]
      have hlen' : ids'.val.length < next.span.stop.val := by simp [hid]; scalar_tac
      have hn' : (specSource src).length - next.span.stop.val < n := by scalar_tac
      apply WP.spec_mono (more t ids' next _ _ vt (hlo.trans hlt.le) hupper hn' hlen'
        (hvalues.grow ha) hx)
      intro result h
      apply WP.spec_mono h
      rintro ⟨r, out⟩ ⟨hm', vo, ha', hl', hr⟩
      refine ⟨hm'.trans hm, vo, ha.trans ha', hl.trans hl', ?_⟩
      rw [hm] at hr
      cases r with
      | Err e =>
        cases e with
        | Miss => exact ⟨by simp, by simp only [bindReply, hr.2]⟩
        | TooLarge => exact hr
        | Lexical _ | SyntaxError _ | Exhausted => simp only [bindReply, hr]
      | Ok xs =>
        obtain ⟨nodes, rest, hw, hrel, ht'⟩ := hr
        refine ⟨nodes, tr.append rest, by simp only [bindReply, hw], hrel, ?_⟩
        rw [ht', ht, List.append_assoc]
        rfl

theorem type_items_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (hlo : 0 < pos.val) (hhi : pos.val ≤ (specSource src).length)
    (ih : TypeSpec src depth) :
    type_items src s pos depth ⦃ r out =>
      Post false (fun xs => xs.span.stop.val) (ItemsRel (specSource src)) s r out
        (typeItemsReply (specSource src) ⟨specMode s.mode⟩ depth.val pos.val) ⦄ := by
  unfold type_items typeItemsReply
  apply Post.bind (ih s pos h)
  · intro e u
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rintro item t v tr hm vt _ he ⟨_, hv⟩
  have hb := (run_safe grammar (specSource src) depth.val .type ⟨specMode s.mode⟩
    pos.val hhi v _ tr he).bounds
  simp [core.result.Result.Insts.CoreOpsTry.branch, ← hm]
  apply WP.spec_bind (type_items_loop_spec src depth pos ih
    ((specSource src).length - item.span.stop.val + 1) t (alloc.vec.Vec.new _) item [] v vt
    hb.1 hb.2 (Nat.lt_succ_self _) (hlo.trans_le hb.1) rfl hv)
  exact fun _ h => h

end seedbed_typescript.parser.types
