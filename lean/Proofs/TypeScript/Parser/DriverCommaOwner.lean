import Proofs.TypeScript.Parser.DriverIndexClose
import Proofs.TypeScript.Parser.DriverHeritageFinish
import Proofs.TypeScript.Parser.DriverDeclarationFinish
import Proofs.TypeScript.Parser.DriverAttributeClose
import Proofs.TypeScript.Parser.DriverCommaClose
import Proofs.TypeScript.Parser.DriverChain
import Proofs.TypeScript.Parser.DriverPrefix
import Spec.TypeScript.Full.PropertyListRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.comma

open Spec.TypeScript
open list (Head)

def Owner.canPublish : Owner → Prop
  | .Heritage _ => U32.max < Usize.max
  | .Attributes _ _ => U32.max < Usize.max
  | .Declarations _ => U32.max < Usize.max
  | _ => True

def Owner.output : Owner → Type
  | .Index => Full.Delimited
  | .Heritage _ => Full.Node
  | .Attributes _ _ => Full.Node
  | .Declarations _ => Full.Node
  | .Properties => Initial.Items Full.Node
  | .Enclosed _ => Full.Delimited

def Owner.rel : (o : Owner) → Source → full.Parser → dispatch.Value → o.output → Nat → Prop
  | .Index => dispatch.DelimitedValue
  | .Heritage _ => dispatch.NodeValue
  | .Attributes _ _ => dispatch.NodeValue
  | .Declarations _ => dispatch.NodeValue
  | .Properties => dispatch.ItemsValue
  | .Enclosed _ => dispatch.DelimitedValue

def Owner.doneWith : (o : Owner) → Full.Read.Input → Initial.Context → Nat →
    Initial.Items Full.Node → Initial.Reply o.output
  | .Index => Full.indexFinish
  | .Heritage e => fun src => Full.heritageFinish e src.bytes
  | .Attributes a l => Full.attributeFinish a l
  | .Declarations kind => fun src => Full.variableFinish kind.spec false src.bytes
  | .Properties => fun _ _ _ => Full.propertyDone
  | .Enclosed p => Full.enclosedFinish p.form

def Owner.item : Owner → rule.NodeRule
  | .Index => .Parameter
  | .Heritage _ => .HeritageElement
  | .Attributes _ _ => .AttributeEntry
  | .Declarations _ => .VariableDeclaration
  | .Properties => .Property
  | .Enclosed .Arguments => .Argument
  | .Enclosed .Parameters => .Parameter
  | .Enclosed .TypeParameters => .TypeParameter

theorem Owner.acceptsCursor (o : Owner) : nodeLike o.item = true := by
  cases o with
  | Index => rfl
  | Heritage _ => rfl
  | Attributes _ _ => rfl
  | Declarations _ => rfl
  | Properties => rfl
  | Enclosed p => cases p <;> rfl

def Owner.read (o : Owner) (src : reader.Input) (ctx : Initial.Context) (depth : Nat) :
    Nat → Initial.Reply Full.Node :=
  let raw := nodeRun src.spec depth o.item ctx
  match o with
  | .Index => raw
  | .Heritage _ => raw
  | .Attributes _ _ => raw
  | .Declarations _ => raw
  | .Properties => Full.propertyRead src.spec ctx raw
  | .Enclosed _ => raw

theorem Owner.progress (o : Owner) (src : reader.Input) (ctx : Initial.Context) (depth : Nat) :
    Full.ArrayProgress src.spec (o.read src ctx depth) := by
  cases o with
  | Index => exact nodeProgress .Parameter rfl
  | Heritage _ => exact nodeProgress .HeritageElement rfl
  | Attributes _ _ => exact nodeProgress .AttributeEntry rfl
  | Declarations _ => exact nodeProgress .VariableDeclaration rfl
  | Properties => exact Full.propertyRead_progress (nodeProgress .Property rfl)
  | Enclosed p =>
    cases p with
    | Arguments => exact nodeProgress .Argument rfl
    | Parameters => exact nodeProgress .Parameter rfl
    | TypeParameters => exact nodeProgress .TypeParameter rfl

theorem finish_spec {src : reader.Input} {s t : full.Parser} {head : Head}
    {ctx : Initial.Context} {items : Initial.Items Full.Node} {first : Initial.Derivation}
    {depth : Nat} (o : Owner) (hm : ctx.mode = specMode t.mode) (ext : full.Extends s t)
    (valid : head.Valid src.spec t items)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens)
    (hc : head.context = full.project ctx) (publish : o.canPublish) :
    finish src t o head ⦃ k u => Delivers src depth (relatedPost (o.rel src.spec) s
      (Initial.prependReply first (o.doneWith src.spec ctx head.start.val items))) k u ⦄ := by
  cases o with
  | Index =>
    rw [finish]
    apply WP.spec_mono (index_close_spec src t head ctx hm ext.2.1 hc valid.lo valid.rel)
    rintro ⟨step, out⟩ ⟨r, rfl, result⟩
    apply Delivers.done
    exact dispatch.StagePost.prepend ext ht Full.indexFinish_committed Full.indexFinish_settled result
  | Heritage e =>
    rw [finish]
    exact heritage_clause.finish_spec src s t head ctx items first e hc publish ext valid ht
  | Attributes a l =>
    rw [finish]
    exact import_attributes.finish_spec src s t head ctx items first a l hm hc publish ext valid ht
  | Declarations kind =>
    rw [finish]
    exact declarations.finish_spec src s t head ctx items first kind false hc publish ext valid ht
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
