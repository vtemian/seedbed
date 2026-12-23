import Proofs.TypeScript.Parser.DriverPublish
import Proofs.TypeScript.Parser.DriverPrefix
import Proofs.TypeScript.Parser.FullItems
import Spec.TypeScript.Full.ArrayLiteralRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.array

open Spec.TypeScript

def Form.target : Form → Full.CollectionForm
  | .Array => .array
  | .Object => .object

private def closeToken : Form → token.TokenKind
  | .Array => .RightBracket
  | .Object => .RightBrace

private def literalKind (f : Form) (items : full.Items) (multi : Bool) : full.Kind :=
  match f with
  | .Array => .ArrayLiteralExpression items multi
  | .Object => .ObjectLiteralExpression items multi

private theorem closing_eq (f : Form) : closing f = ok (closeToken f) := by
  cases f <;> rfl

private theorem closeToken_eq (f : Form) : specTokenKind (closeToken f) = f.target.closing := by
  cases f <;> rfl

private theorem literal_kind_eq (f : Form) (items : full.Items) (multi : Bool) :
    literal_kind f items multi = ok (literalKind f items multi) := by
  cases f <;> rfl

private theorem build_span (f : Form) (ctx : Initial.Context) (span : Span)
    (v : Initial.Items Full.Node) (multi : Bool) :
    (f.target.build ctx span v multi).span = span := by
  cases f <;> rfl

theorem close_spec (src : Slice U8) (t : full.Parser) (head : Literal) (items : full.Items)
    (ctx : Initial.Context) {v : Initial.Items Full.Node} (hm : ctx.mode = specMode t.mode)
    (hc : head.context = full.project ctx) (h : t.log.Valid) (h32 : U32.max < Usize.max)
    (lo : head.left.start.val ≤ items.span.stop.val)
    (rel : full.ItemsRel (specSource src) t items v items.span.stop.val) :
    close src t head items ⦃ next out => ∃ r, next = .Done r ∧
      dispatch.StagePost (NodeValue (specSource src)) t r out
        (Full.collectionClose head.form.target (specSource src) ctx head.left.start.val
          head.multi_line v items.span.stop.val) ⦄ := by
  unfold close Full.collectionClose
  apply WP.spec_bind (scanner.scan_correct src items.span.stop .Normal t.mode)
  intro item hi
  simp only [specGoal, ← hm] at hi
  rw [← hi]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact ⟨_, rfl, .refl h, rfl⟩
  | Ok right =>
    simp only [specScan, closing_eq, Std.bind_ok, kind_ne, closeToken_eq,
      show (specToken right).kind = specTokenKind right.kind by rfl]
    by_cases hr : specTokenKind right.kind = head.form.target.closing
    case neg =>
      simp only [ite_eq_right hr, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
      exact ⟨_, rfl, .refl h, rfl⟩
    simp only [ite_eq_left hr, Bool.false_eq_true, ↓reduceIte]
    step with trace.Trace.trace_push_spec t.log right h as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      exact ⟨_, rfl, .refl h, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from h))⟩
    simp only [literal_kind_eq, Std.bind_ok]
    have ext := full.Extends.append_log (s := t) hv ht
    have bounds := (Initial.scan_valid (t := specToken right) hi.symm).1.1.bounds
    let u := { t with log }
    let node : full.Node :=
      ⟨⟨head.left.start, right.span.stop⟩, head.context, literalKind head.form items head.multi_line⟩
    let value := head.form.target.build ctx (specSpan node.span) v head.multi_line
    have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
        node = some value := by
      have span : node.span.start.val ≤ node.span.stop.val ∧
          node.span.stop.val ≤ (specSource src).length := ⟨Nat.le_trans lo bounds.1, bounds.2⟩
      rw [full.decodeNode, ite_eq_left span]
      dsimp only [node, value]
      cases head.form <;> simp only [literalKind, hc, rel.2] <;> rfl
    apply WP.spec_mono (driver.publish_spec (s := u) hv h32 hd
      (build_span head.form ctx (specSpan node.span) v head.multi_line))
    rintro ⟨next, out⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, nodeRel⟩)⟩
    · exact ⟨_, rfl, ext.trans more, Or.inl size⟩
    · refine ⟨_, rfl, ext.trans more, _, _, _, rfl, ⟨p, rfl, nodeRel⟩, ?_⟩
      simp [same, u, ht]

end seedbed_typescript.parser.driver.array
