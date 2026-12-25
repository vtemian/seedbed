import Proofs.TypeScript.Parser.DriverObjectMarks
import Proofs.TypeScript.Parser.DriverCursorCarry
import Proofs.TypeScript.Parser.DriverParameterFront
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.object_entry

open Spec.TypeScript

abbrev call (src : reader.Input) (q : full.Request) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val

abbrev Nodes (src : reader.Input) (s : full.Parser) (q : full.Request) (a : Initial.Reply Full.Node) :=
  Delivers src (q.depth.val + 1) (nodePost src s a)

abbrev Data (src : reader.Input) (s : full.Parser) (q : full.Request) (pos : Nat)
    (a : Initial.Reply Full.Node) :=
  Delivers src (q.depth.val + 1) (cursorPost src pos s a)

abbrev Modifiers := Option (Initial.Items Full.Node)

structure Ready (src : reader.Input) (s t : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (first : Initial.Derivation) : Prop where
  mode : ctx.mode = specMode t.mode
  context : q.context = full.project ctx
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src q.depth.val
  ext : full.Extends s t
  tokens : groups.recorded s t first

def Lower (src : Full.Read.Input) (ctx : Initial.Context) (start : Usize) (pos : Nat) : Prop :=
  start.val ≤ pos ∨ ∃ x : token.Token,
    Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok (specToken x) ∧ start = x.span.start

def Mods (src : Source) (t : full.Parser) (ms : Option full.Items) (mods : Modifiers) :=
  full.resolveOptionalItems src (full.decode src t.nodes.val) ms = some mods

variable {src : reader.Input} {s t u : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {first tr : Initial.Derivation} {start : Usize} {stop : Nat} {value : Full.Node}
  {ms : Option full.Items} {mods : Modifiers}

theorem Ready.grow (h : Ready src s t q ctx first) (more : full.Extends t u)
    (ht : groups.recorded t u tr) :
    Ready src s u q ctx (first.append tr) :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.valid, h.wide,
    h.children, h.ext.trans more, groups.recorded_append h.tokens ht⟩

theorem Ready.same (h : Ready src s t q ctx first) (more : full.Extends t u)
    (ht : u.log.entries = t.log.entries) : Ready src s u q ctx first :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.valid, h.wide,
    h.children, h.ext.trans more, by unfold groups.recorded; rw [ht]; exact h.tokens⟩

theorem Ready.atPos (h : Ready src s t q ctx first) (pos : Usize) :
    Ready src s t {q with pos} ctx first :=
  ⟨h.mode, h.context, h.valid, h.wide, h.children, h.ext, h.tokens⟩

theorem Mods.grow (h : Mods src.spec t ms mods) (more : full.Extends t u) :
    Mods src.spec u ms mods :=
  full.resolveOptionalItems_grow h more.2.2.1

theorem Lower.named (h : Lower src.spec ctx start q.pos.val)
    (hit : call src q .property_name ctx q.pos.val = .hit value stop tr) :
    start.val ≤ stop := by
  rcases h with lo | ⟨x, scan, rfl⟩
  · exact lo.trans (Full.Read.run_hit_le hit)
  exact (reader.scanned_bounds (x := x) scan).1.trans (Full.objectName_bound scan hit)

theorem Lower.reference (h : Lower src.spec ctx start q.pos.val)
    (hit : call src q .identifier_reference ctx q.pos.val = .hit value stop tr) :
    start.val ≤ stop := by
  rcases h with lo | ⟨x, scan, rfl⟩
  · exact lo.trans (Full.Read.run_hit_le hit)
  exact (reader.scanned_bounds (x := x) scan).1.trans (Full.objectReference_bound scan hit)

theorem rollback_node [src.Fresh] (h : s.log.Valid) (ext : full.Extends s t) {depth : Nat} :
    paren_arrow.rollback t s.log.live ⦃ next u =>
      Delivers src depth (nodePost src s (.fail .miss)) next u ⦄ := by
  unfold paren_arrow.rollback
  apply WP.spec_bind (trace.Trace.rollback_entries h ext.2.1 ext.2.2.2)
  rintro log ⟨valid, _, tokens⟩
  simp only [failed, Std.bind_ok, WP.spec_ok]
  apply Delivers.done
  exact ⟨⟨ext.1, valid, ext.2.2.1, by simp [tokens]⟩, tokens, rfl⟩

theorem marked {a : Initial.Reply Full.Node} {label : String} {r : Rule} {pos : Nat}
    (left : r ≠ .left_hand_side) (imported : r ≠ .import_type) :
    nodePost src s (Initial.markReply r label pos a) = nodePost src s a := by
  funext reply out
  cases a with
  | fail => rfl
  | hit v p trail =>
    cases reply with
    | Err e =>
      cases e with
      | Pending => simp [nodePost, relatedPost, dispatch.StagePost, Initial.markReply]
      | Parse e => cases e <;>
          simp [nodePost, relatedPost, dispatch.StagePost, full.FailurePost, Initial.markReply]
    | Ok item =>
      simp [nodePost, relatedPost, dispatch.StagePost, full.HitPost, Initial.markReply,
        left, imported]

theorem methodMarked {a : Initial.Reply Full.Node} {label : String} {pos : Nat} :
    nodePost src s (Initial.markReply .method_declaration label pos a) = nodePost src s a :=
  marked (by decide) (by decide)

theorem accessorMarked {a : Initial.Reply Full.Node} {label : String} {pos : Nat} {getter : Bool} :
    nodePost src s (Initial.markReply (Full.accessorTarget getter) label pos a) = nodePost src s a :=
  marked (by cases getter <;> decide) (by cases getter <;> decide)

theorem dataMarked {a : Initial.Reply Full.Node} {label : String} {pos : Nat} :
    cursorPost src pos s (Initial.markReply .property label pos a) = cursorPost src pos s a := by
  funext reply out
  cases a with
  | fail => rfl
  | hit v p trail =>
    cases reply with
    | Err e =>
      cases e with
      | Pending => simp [cursorPost, relatedPost, dispatch.StagePost, Initial.markReply]
      | Parse e => cases e <;>
          simp [cursorPost, relatedPost, dispatch.StagePost, full.FailurePost, Initial.markReply]
    | Ok item =>
      simp [cursorPost, relatedPost, dispatch.StagePost, full.HitPost, Initial.markReply]

end seedbed_typescript.parser.driver.object_entry
