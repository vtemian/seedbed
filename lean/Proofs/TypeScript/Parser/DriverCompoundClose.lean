import Proofs.TypeScript.Parser.DriverPrefix
import Proofs.TypeScript.Parser.DriverTypeClose
import Proofs.TypeScript.Parser.FullItems
import Spec.TypeScript.Full.CompoundRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.compound

open Spec.TypeScript

def Form.target : Form → Full.CompoundForm
  | .Tuple => .tuple
  | .Literal => .literal

private def closeToken : Form → token.TokenKind
  | .Tuple => .RightBracket
  | .Literal => .RightBrace

private def compoundKind (f : Form) (items : full.Items) : full.Kind :=
  match f with
  | .Tuple => .TupleType items
  | .Literal => .TypeLiteral items

private theorem closing_eq (f : Form) : closing f = ok (closeToken f) := by
  cases f <;> rfl

private theorem closeToken_eq (f : Form) : specTokenKind (closeToken f) = f.target.closing := by
  cases f <;> rfl

private theorem compoundKind_eq (f : Form) (items : full.Items) :
    kind f items = ok (compoundKind f items) := by
  cases f <;> rfl

private theorem emit_spec (src : Source) (s : full.Parser) (f : Form) (context : full.Context)
    (span : text.Span) (items : full.Items) (ctx : Initial.Context) {v : Initial.Items Full.Node}
    (hc : context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (bounds : span.start.val ≤ span.stop.val ∧ span.stop.val ≤ src.length)
    (rel : full.ItemsRel src s items v items.span.stop.val) :
    emit s f context span items ⦃ next out =>
      Published src s (f.target.build ctx (specSpan span) v) span.stop.val next out ⦄ := by
  simp only [emit, compoundKind_eq, Std.bind_ok]
  refine publish_spec h h32 ?_ ?_
  · rw [full.decodeNode, ite_eq_left bounds]
    cases f <;> simp only [compoundKind, hc, rel.2] <;> rfl
  · cases f <;> rfl

theorem close_spec (src : Slice U8) (s : full.Parser) (f : Form) (context : full.Context)
    (start : Usize) (items : full.Items) (ctx : Initial.Context) {v : Initial.Items Full.Node}
    (hm : ctx.mode = specMode s.mode) (hc : context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (lo : start.val ≤ items.span.stop.val)
    (rel : full.ItemsRel (specSource src) s items v items.span.stop.val) :
    close src s (f, context) start items ⦃ next out => ∃ r, next = .Done r ∧
      dispatch.StagePost (NodeValue (specSource src)) s r out
        (Full.compoundClose f.target (specSource src) ctx start.val v items.span.stop.val) ⦄ := by
  have probe : context.type_probe = ctx.flags.typeProbe := by rw [hc]; rfl
  have unfold_close : close src s (f, context) start items = (do
      let (r, u) ← type_close.read src s items.span.stop (closeToken f) ctx.flags.typeProbe
      match r with
      | .Ok stop => emit u f context ⟨start, stop⟩ items
      | .Err e => do
        let step ← failed e
        ok (step, u)) := by
    simp only [close, closing_eq, Std.bind_ok, ← probe]
    rfl
  rw [unfold_close, Full.compoundClose]
  apply WP.spec_bind (type_close.read_spec src s items.span.stop (closeToken f) ctx hm h rel.bounds.2)
  rintro ⟨r, u⟩ ⟨more, post⟩
  rw [closeToken_eq] at post
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    refine ⟨_, rfl, more, ?_⟩
    cases e
    case Miss => exact False.elim (Full.typeCloseReply_committed post.2)
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok stop =>
    obtain ⟨right, q, last, hit, ⟨endEq, rfl, le, bound⟩, seen⟩ := post
    rw [hit]
    simp only [Initial.cutReply, Initial.bindReply, endEq]
    apply WP.spec_mono (emit_spec (specSource src) u f context ⟨start, stop⟩ items ctx
      hc more.2.1 h32 ⟨lo.trans le, bound⟩ (rel.grow more.2.2.1))
    rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, nodeRel⟩)⟩
    · exact ⟨_, rfl, more.trans grow, Or.inl size⟩
    · refine ⟨_, rfl, more.trans grow, _, _, _, rfl, ⟨p, rfl, nodeRel⟩, ?_⟩
      simp [same, seen, Initial.Derivation.append]

end seedbed_typescript.parser.driver.compound
