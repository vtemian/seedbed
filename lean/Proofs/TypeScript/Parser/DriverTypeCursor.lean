import Proofs.TypeScript.Parser.DriverChain
import Proofs.TypeScript.Parser.DriverCut
import Proofs.TypeScript.Parser.DriverPending
import Spec.TypeScript.Full.PrimaryTypeRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser

open Spec.TypeScript

namespace dispatch

theorem StagePost.cursor {src : Source} {s t : full.Parser} {r : driver.Reply}
    {a : Initial.Reply Full.Node} (h : StagePost (NodeValue src) s r t a) (pos : Nat) :
    StagePost (CursorValue src pos) s r t a := by
  obtain ⟨ext, result⟩ := h
  refine ⟨ext, ?_⟩
  cases r with
  | Err err => cases err <;> exact result
  | Ok x =>
    obtain ⟨v, stop, tr, hit, rel, tokens⟩ := result
    exact ⟨v, stop, tr, hit, Or.inl rel, tokens⟩

end dispatch

namespace driver

abbrev cursorPost (src : Slice U8) (pos : Nat) :=
  relatedPost (dispatch.CursorValue (specSource src) pos)

theorem Delivers.cursor {src : Slice U8} {s t : full.Parser} {k : Step} {depth : Nat}
    {a : Initial.Reply Full.Node} (h : Delivers src depth (nodePost src s a) k t) (pos : Nat) :
    Delivers src depth (cursorPost src pos s a) k t :=
  h.mono fun _ _ result => dispatch.StagePost.cursor result pos

theorem Children.cursorNode {src : Slice U8} {q : full.Request} {s : full.Parser}
    {ctx : Initial.Context} (ih : Children src q.depth.val) (k : rule.NodeRule)
    (okKind : nodeLike k = true) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) :
    enter src s q (.Node k) ⦃ next t => Delivers src q.depth.val (cursorPost src q.pos.val s
      (nodeRun (specSource src) q.depth.val k ctx q.pos.val)) next t ⦄ := by
  by_cases plain : plainNode k = true
  · apply WP.spec_mono (ih.node k plain hm hc h)
    rintro ⟨next, t⟩ go
    exact go.cursor _
  have eligible : EntryContext (specSource src) s (rule.decode (.Node k)) q.context ctx := by
    cases k <;> first | exact hc | contradiction
  apply WP.spec_mono (ih s q (.Node k) ctx rfl hm eligible h)
  rintro ⟨next, t⟩ go
  apply go.mono
  intro r out post
  cases k <;> first | contradiction | exact post

theorem cursor_pending_spec {src : Slice U8} {s t : full.Parser} {target : rule.Rule}
    {d pos : Nat} {answer : Initial.Reply Full.Node} (h : s.log.Valid) (ext : full.Extends s t)
    (eq : answer = .fail (.pending (rule.decode target))) :
    pending t s.log.live target ⦃ next u => Delivers src d (cursorPost src pos s answer) next u ⦄ := by
  apply WP.spec_mono (pending_spec (src := src) (d := d) h ext eq)
  rintro ⟨next, u⟩ go
  exact go.cursor _

end driver
end seedbed_typescript.parser
