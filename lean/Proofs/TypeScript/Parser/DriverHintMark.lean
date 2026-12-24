import Proofs.TypeScript.Parser.FullHintObservedTouch
import Proofs.TypeScript.Parser.DriverChoice
import Spec.TypeScript.JSDocHintSegment
import Spec.TypeScript.Full.IncrementalGrowth
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full

open Spec.TypeScript

theorem signal {s t : Parser} {src : Source} {mode : Mode} {pos stop : Nat}
    {tr : Initial.Derivation} (ext : Extends s t) (seen : trace.view t.log.entries = trace.view s.log.entries ++ tr.observed)
    (seg : Initial.Doc.Logical src mode pos stop tr.tokens) (positive : pos < stop)
    (ev : trace.Event) (label : String) (start : Nat) :
    (match ev with
      | .left => trace.Trace.left t.log
      | .imported => trace.Trace.imported t.log) ⦃ log =>
        Extends s { t with log } ∧
        trace.view log.entries = trace.view s.log.entries ++
          Initial.Derivation.observed { tr with marks := ⟨ev.owner, label, start, stop⟩ :: tr.marks } ⦄ := by
  have event : (match ev with
      | .left => trace.Trace.left t.log
      | .imported => trace.Trace.imported t.log) ⦃ log => ev.Touches t.log log ⦄ := by
    cases ev
    · exact trace.Trace.left_spec t.log ext.2.1
    · exact trace.Trace.imported_spec t.log ext.2.1
  apply WP.spec_mono event
  intro log changed
  obtain ⟨hp, fresh⟩ := trace.Trace.observed_touch ext.2.2.2 seen seg positive changed label start
  exact ⟨⟨ext.1, changed.1, ext.2.2.1, hp⟩, fresh⟩

theorem signal_suffix {a b c : trace.Trace} {lead body : Initial.Derivation}
    (first : trace.view b.entries = trace.view a.entries ++ lead.observed)
    (ev : trace.Event) (label : String) (start stop : Nat)
    (last : trace.view c.entries = trace.view b.entries ++
      Initial.Derivation.observed { body with marks := ⟨ev.owner, label, start, stop⟩ :: body.marks }) :
    trace.view c.entries = trace.view a.entries ++
      Initial.Derivation.observed { lead.append body with
        marks := ⟨ev.owner, label, start, stop⟩ :: (lead.append body).marks } := by
  rw [last, first, Initial.Derivation.observed_tag, Initial.Derivation.observed_tag,
    Initial.Derivation.observed_append, Full.HintReport.mark_right, trace.View.assoc]

theorem signal_node {s t : Parser} {src : Full.Read.Input} {depth pos stop : Nat}
    {ctx : Initial.Context} {k : Rule} {v : Full.Node} {p : Parsed} {tr : Initial.Derivation}
    (ext : Extends s t) (seen : trace.view t.log.entries = trace.view s.log.entries ++ tr.observed)
    (strict : Full.ranks.strict k = true) {x : Full.Value k}
    (hit : Full.Read.run (Full.incremental Full.driverRules) src depth k ctx pos = .hit x stop tr)
    (node : NodeRel src t p v stop) (ev : trace.Event) (label : String) (start : Nat) :
    (match ev with
      | .left => trace.Trace.left t.log
      | .imported => trace.Trace.imported t.log) ⦃ log =>
        Extends s { t with log } ∧
        trace.view log.entries = trace.view s.log.entries ++
          Initial.Derivation.observed { tr with marks := ⟨ev.owner, label, start, stop⟩ :: tr.marks } ⦄ := by
  have stop_bound := node.2.2.bounds.2
  rw [node.2.1] at stop_bound
  have bound : pos ≤ src.length := (Full.Read.run_hit_le hit).trans (node.1.le.trans stop_bound)
  have seg := Full.Read.run_logical (src := src) bound hit
  exact signal ext seen seg (Full.Read.incremental_progress strict bound hit).1 ev label start

end seedbed_typescript.parser.full

namespace seedbed_typescript.parser.dispatch

open Spec.TypeScript

theorem StagePost.tag_error {A B : Type} {rel : full.Parser → A → B → Nat → Prop}
    {s t : full.Parser} {e : StageError} {a : Initial.Reply B}
    (h : StagePost rel s (.Err e) t a) (owner : Rule) (label : String) (pos : Nat) :
    StagePost rel s (.Err e) t (Initial.markReply owner label pos a) := by
  obtain ⟨ext, post⟩ := h
  refine ⟨ext, ?_⟩
  cases e with
  | Pending => exact ⟨post.1, by rw [post.2]; rfl⟩
  | Parse why =>
    cases why
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl

end seedbed_typescript.parser.dispatch
