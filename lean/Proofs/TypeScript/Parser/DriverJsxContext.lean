import Proofs.TypeScript.Parser.FullPost
import Spec.TypeScript.Full.DriverRun
import Spec.TypeScript.Full.JsxNameShape
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver

open Spec.TypeScript

inductive Linked (src : Source) (s : full.Parser) (actual : full.Context) (ctx : Initial.Context) :
    Prop where
  | plain (context : actual = full.project ctx)
      (external : ∀ key, ctx.flags.jsxEntry = .child key → key = []) : Linked src s actual ctx
  | parent {id : full.NodeId} {«name» : Full.Node}
      (context : actual = { full.project ctx with jsx_entry := .Parent id })
      (entry : ctx.flags.jsxEntry = .child («name».jsxKey src))
      (means : full.Means src s id «name») (shape : Full.JsxName «name») : Linked src s actual ctx

abbrev EntryContext (src : Source) (s : full.Parser) (r : Rule) (actual : full.Context)
    (ctx : Initial.Context) : Prop :=
  match r with
  | .jsx_element | .jsx_child | .jsx_children | .jsx_attribute_value => Linked src s actual ctx
  | _ => actual = full.project ctx

variable {src : Source} {s t : full.Parser} {actual : full.Context} {ctx : Initial.Context}
  {q : full.Request}

theorem EntryContext.inactive {r : Rule} (e : EntryContext src s r actual ctx)
    (off : Full.driverRules r ≠ true) : actual = full.project ctx := by
  cases r <;> first | exact e | contradiction

theorem Linked.grow (hc : Linked src s actual ctx) (ext : full.Extends s t) :
    Linked src t actual ctx := by
  cases hc with
  | plain h external => exact .plain h external
  | parent h key hm shape => exact .parent h key (hm.grow ext.2.2.1) shape

theorem Linked.root (s : full.Parser) (ctx : Initial.Context) :
    Linked src s (full.project (ctx.enter (.jsx .expression))) (ctx.enter (.jsx .expression)) :=
  .plain rfl (by intro k h; contradiction)

theorem Linked.attribute (s : full.Parser) (ctx : Initial.Context) :
    Linked src s (full.project (ctx.enter (.jsx .attribute))) (ctx.enter (.jsx .attribute)) :=
  .plain rfl (by intro k h; contradiction)

theorem Linked.empty (s : full.Parser) (ctx : Initial.Context) :
    Linked src s (full.project (ctx.enter (.jsx (.child [])))) (ctx.enter (.jsx (.child []))) :=
  .plain rfl (by intro k h; exact (Initial.JsxEntry.child.inj h).symm)

theorem jsx_pair.strip_plain (h : q.context = full.project ctx) : jsx_pair.strip q = ok q := by
  obtain ⟨pos, depth, context⟩ := q
  dsimp at h
  subst context
  cases e : ctx.flags.jsxEntry <;>
    simp [jsx_pair.strip, full.project, full.projectEntry, e]

theorem Linked.strip_eq (h : Linked src s q.context ctx) :
    jsx_pair.strip q = ok { q with context := full.project ctx } := by
  cases h with
  | plain hc _ => rw [jsx_pair.strip_plain hc, ← hc]
  | parent hc entry =>
    unfold jsx_pair.strip
    simp [hc, full.project, full.projectEntry, entry]

theorem Linked.child_eq (h : Linked src s actual ctx) :
    (match actual.jsx_entry with | .Child | .Parent _ => true | _ => false) =
      (ctx.flags.jsxEntry.goal == .jsxChild) := by
  cases h with
  | plain hc _ =>
    rw [hc]
    cases e : ctx.flags.jsxEntry <;> simp [e, full.project, full.projectEntry, Initial.JsxEntry.goal]
  | parent hc entry => rw [hc, entry]; rfl

end seedbed_typescript.parser.driver
