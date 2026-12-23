import Proofs.TypeScript.Parser.DriverCommaClose
import Proofs.TypeScript.Parser.DriverChain
import Proofs.TypeScript.Parser.DriverPrefix
import Spec.TypeScript.Full.PropertyListRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.comma

open Spec.TypeScript
open list (Head)

def Owner.output : Owner → Type
  | .Properties => Initial.Items Full.Node
  | .Enclosed _ => Full.Delimited

def Owner.rel : (o : Owner) → Source → full.Parser → dispatch.Value → o.output → Nat → Prop
  | .Properties => dispatch.ItemsValue
  | .Enclosed _ => dispatch.DelimitedValue

def Owner.doneWith : (o : Owner) → Source → Initial.Context → Nat →
    Initial.Items Full.Node → Initial.Reply o.output
  | .Properties => fun _ _ _ => Full.propertyDone
  | .Enclosed p => Full.enclosedFinish p.form

def Owner.item : Owner → rule.NodeRule
  | .Properties => .Property
  | .Enclosed .Arguments => .Argument
  | .Enclosed .Parameters => .Parameter
  | .Enclosed .TypeParameters => .TypeParameter

theorem Owner.plain (o : Owner) : plainNode o.item = true := by
  cases o with
  | Properties => rfl
  | Enclosed p => cases p <;> rfl

def Owner.read (o : Owner) (src : Slice U8) (ctx : Initial.Context) (depth : Nat) :
    Nat → Initial.Reply Full.Node :=
  let raw := nodeRun (specSource src) depth o.item ctx
  match o with
  | .Properties => Full.propertyRead (specSource src) ctx raw
  | .Enclosed _ => raw

theorem Owner.progress (o : Owner) (src : Slice U8) (ctx : Initial.Context) (depth : Nat) :
    Full.ArrayProgress (specSource src) (o.read src ctx depth) := by
  cases o with
  | Properties => exact Full.propertyRead_progress (nodeProgress .Property rfl)
  | Enclosed p =>
    cases p with
    | Arguments => exact nodeProgress .Argument rfl
    | Parameters => exact nodeProgress .Parameter rfl
    | TypeParameters => exact nodeProgress .TypeParameter rfl

theorem finish_spec {src : Slice U8} {s t : full.Parser} {head : Head}
    {ctx : Initial.Context} {items : Initial.Items Full.Node} {first : Initial.Derivation}
    {depth : Nat} (o : Owner) (hm : ctx.mode = specMode t.mode) (ext : full.Extends s t)
    (valid : head.Valid (specSource src) t items)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    finish src t o head ⦃ k u => Delivers src depth (relatedPost (o.rel (specSource src)) s
      (Initial.prependReply first (o.doneWith (specSource src) ctx head.start.val items))) k u ⦄ := by
  cases o with
  | Properties =>
    rw [finish, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, items, items.span.stop, first.append {}, rfl,
      ⟨head.items, rfl, ?_⟩, ?_⟩
    · rw [show items.span.stop = head.items.span.stop.val from congrArg Span.stop valid.rel.span]
      exact valid.rel
    · simp [ht, Initial.Derivation.append]
  | Enclosed p =>
    rw [finish]
    apply WP.spec_mono (close_enclosed_spec src t head ctx p hm ext.2.1 valid.lo valid.rel)
    rintro ⟨step, out⟩ ⟨r, rfl, result⟩
    apply Delivers.done
    exact dispatch.StagePost.prepend ext ht Full.enclosedFinish_committed Full.enclosedFinish_settled result

end seedbed_typescript.parser.driver.comma
