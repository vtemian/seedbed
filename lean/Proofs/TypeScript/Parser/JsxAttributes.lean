import Proofs.TypeScript.Parser.ExpressionStep
import Proofs.TypeScript.Parser.Gather
import Proofs.TypeScript.Parser.Items
import Proofs.TypeScript.Parser.NodeBody
import Spec.TypeScript.Fuel
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jsx

open Spec.TypeScript Spec.TypeScript.Initial

def attributesNode (pos : Nat) (vs : List Node) (stop : Nat) : Node :=
  let start := (vs.head?.map fun v => v.span.start).getD pos
  .mk ⟨start, stop⟩ (.jsxAttributes ⟨⟨pos, stop⟩, vs, false⟩)

def attributesReply (src : Source) (ctx : Context) (depth pos : Nat) : Reply Node :=
  gatherReply (attributesNode pos) []
    (gather (run grammar src depth .jsx_attribute ctx) pos (src.length - pos + 1))

private def finishAttributes (pos : Usize)
    (result : Parser × alloc.vec.Vec tree.NodeId × Usize × Usize × error.ParseError) :
    Computation Parsed := do
  let (s, ids, start, stop, e) := result
  match e with
  | .Miss => s.node ⟨start, stop⟩ (.JsxAttributes ⟨⟨pos, stop⟩, ids, false⟩)
  | .Lexical _ => ok (.Err e, s)
  | .SyntaxError _ => ok (.Err e, s)
  | .Exhausted => ok (.Err .Exhausted, s)
  | .TooLarge => ok (.Err .TooLarge, s)

private theorem next_start {src : Source} {a : tree.Arena} {ids : List tree.NodeId}
    {done : List Node} {pos start : Usize} {p : Parsed} {v : Node}
    (hids : Resolved src a ids done)
    (hfirst : (done.head?.map fun x => x.span.start).getD pos.val = start.val)
    (hs : v.span = specSpan p.span) :
    ((done ++ [v]).head?.map fun x => x.span.start).getD pos.val =
      (if ids.length = 0 then p.span.start else start).val := by
  unfold Resolved at hids
  cases ids with
  | nil =>
    simp at hids
    simp [hids, hs, specSpan]
  | cons i ids =>
    cases done with
    | nil =>
      rw [List.mapM_cons] at hids
      cases hi : resolve (decode src a.nodes.val) i <;>
        cases ht : ids.mapM (resolve (decode src a.nodes.val)) <;> simp [hi, ht] at hids
    | cons => simpa using hfirst

private theorem attributes_loop_spec (src : Slice U8) (depth pos : Usize)
    (h32 : U32.max < Usize.max) (ih : JsxAttributeSpec src depth) (n : Nat)
    (s : Parser) (ids : alloc.vec.Vec tree.NodeId) (start stop : Usize) (done : List Node)
    (hv : s.log.Valid) (hlo : pos.val ≤ stop.val) (hhi : stop.val ≤ (specSource src).length)
    (hn : (specSource src).length - stop.val < n) (hlen : ids.val.length ≤ stop.val)
    (hids : Resolved (specSource src) s.arena ids.val done)
    (hfirst : (done.head?.map fun x => x.span.start).getD pos.val = start.val)
    (hb : start.val ≤ stop.val) :
    jsx_attributes_loop depth src s ids start stop ⦃ result =>
      finishAttributes pos result ⦃ r out => NodeBodyPost (specSource src) s r out
        (gatherReply (attributesNode pos.val) done
          (gather (run grammar (specSource src) depth.val .jsx_attribute (.root (specMode s.mode)))
            stop.val n)) ⦄ ⦄ := by
  induction n generalizing s ids start stop done with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n more =>
    unfold jsx_attributes_loop
    step with ih s stop hv as ⟨r, t, hp⟩
    obtain ⟨hm, vt, ha, hl, hr⟩ := hp
    cases r with
    | Err e =>
      cases e with
      | Miss =>
        simp only [WP.spec_ok, finishAttributes, gatherReply, gather, hr.2, bindReply,
          List.append_nil]
        apply WP.spec_mono (Parser.parser_node_hit (specSource src) s t ⟨start, stop⟩ _
          (attributesNode pos.val done stop.val) {} h32 hm vt ha hl
          (by simp [hr.1 rfl]) _)
        · rintro ⟨_, _⟩ hh
          apply Post.weaken
          exact hh
        · have hs := hids.grow (b := t.arena) ha
          simp [decodeNode, decodeKind, decodeItems, specSpan, attributesNode, hfirst, hlo, hb,
            hhi, hs]
      | TooLarge =>
        simp [finishAttributes]
        exact ⟨hm, vt, ha, hl, hr⟩
      | Lexical _ | SyntaxError _ | Exhausted =>
        simp [finishAttributes]
        exact ⟨hm, vt, ha, hl, by rw [gather, hr]; rfl⟩
    | Ok p =>
      obtain ⟨v, tr, he, hx, ht⟩ := hr
      obtain ⟨hlt, hup⟩ := run_progress (by rfl) hhi he
      rw [gatherReply_next _ _ n he hlt]
      let first := if ids.val.length = 0 then p.span.start else start
      have hnext : first.val ≤ p.span.stop.val := by
        unfold first
        split
        · exact hx.bounds.1
        · exact hb.trans hlt.le
      have hsel : (if decide (ids.length = 0) then ok (p.span.start, p) else ok (start, p)) =
          ok (first, p) := by
        unfold first
        by_cases h : ids.val.length = 0 <;> simp [alloc.vec.Vec.length, h]
      simp only [alloc.vec.Vec.is_empty, Std.bind_ok, hsel]
      step with alloc.vec.Vec.push_spec ids p.id (by scalar_tac) as ⟨ids', hid⟩
      have hvalues : Resolved (specSource src) t.arena ids'.val (done ++ [v]) := by
        rw [hid]
        exact (hids.grow ha).push hx.2
      have hn' : (specSource src).length - p.span.stop.val < n := by scalar_tac
      have hlen' : ids'.val.length ≤ p.span.stop.val := by simp [hid]; scalar_tac
      apply WP.spec_mono (more t ids' first p.span.stop (done ++ [v]) vt (hlo.trans hlt.le) hup hn'
        hlen' hvalues (next_start hids hfirst hx.1) hnext)
      intro result h
      apply WP.spec_mono h
      rintro ⟨r, out⟩ hpost
      rw [hm] at hpost
      apply Post.prepend _ hm ha hl ht
      exact hpost

theorem attributes_spec (src : Slice U8) (s : Parser) (pos depth : Usize)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (hi : pos.val ≤ (specSource src).length)
    (ih : JsxAttributeSpec src depth) :
    jsx_attributes src s pos depth ⦃ r out => NodeBodyPost (specSource src) s r out
      (attributesReply (specSource src) (.root (specMode s.mode)) depth.val pos.val) ⦄ := by
  unfold jsx_attributes attributesReply
  apply WP.spec_bind (attributes_loop_spec src depth pos h32 ih _ s (alloc.vec.Vec.new _) pos pos []
    h (by simp) hi (Nat.lt_succ_self _) (Nat.zero_le _) rfl rfl (by simp))
  exact fun _ hp => hp

end seedbed_typescript.parser.jsx
