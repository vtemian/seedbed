import Proofs.TypeScript.Parser.FullRecord
import Proofs.TypeScript.Parser.ParserLogical
import Spec.TypeScript.Full.ReadValidity
import Spec.TypeScript.Full.ReadJsxWord
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.jsx_word

open Spec.TypeScript

private theorem pair_error {s t out : full.Parser} {e : error.ParseError} {v : Full.Node}
    {stop : Nat} {tr : Initial.Derivation} {answer : Initial.Reply Full.Node}
    (post : full.FailurePost t out e (.hit v stop tr)) : full.FailurePost s out e answer := by
  cases e
  case TooLarge => exact post
  all_goals simp [full.FailurePost] at post

private theorem record_name {src : Full.Read.Input} {s : full.Parser} {ctx : Initial.Context}
    {x : token.Token} {pos : Nat} (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hi : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag = .ok (specToken x)) :
    primary.record s (full.project ctx) x .Identifier ⦃ r out => full.NodePost src.bytes s r out
      (.hit (Full.Node.jsxIdentifier ctx (specToken x)) x.span.stop.val ⟨[specToken x], []⟩) ⦄ := by
  refine primary.record_spec h h32 ?_ rfl
  erw [full.decodeNode, ite_eq_left (reader.scanned_bounds (x := x) hi)]
  rfl

private theorem publish_pair {src : Source} {s t : full.Parser} {ctx : Initial.Context}
    {ns colon localName : token.Token} {pos : Nat} {a b : full.Parsed}
    (left : full.NodeRel src t a (Full.Node.jsxIdentifier ctx (specToken ns)) ns.span.stop.val)
    (right : full.NodeRel src t b (Full.Node.jsxIdentifier ctx (specToken localName)) localName.span.stop.val)
    (bounds : ns.span.start.val ≤ localName.span.stop.val ∧ localName.span.stop.val ≤ src.length)
    (grow : full.Extends s t) (h32 : U32.max < Usize.max)
    (tokens : trace.view t.log.entries = trace.view s.log.entries ++
      Full.HintReport.bare [specToken ns, specToken colon, specToken localName]) :
    full.Parser.push t ⟨⟨a.span.start, b.span.stop⟩, full.project ctx, .JsxNamespacedName a.id b.id⟩
      ⦃ r out => full.NodePost src s r out
        (Full.jsxNamespaceHit ctx pos (specToken ns) (specToken colon) (specToken localName)) ⦄ := by
  have lo : ns.span.start.val = a.span.start.val := congrArg Span.start left.2.1
  have hi := right.1
  rw [lo, hi] at bounds
  have ha := left.2.2
  have hb := right.2.2
  unfold full.Means at ha hb
  rw [Full.jsxNamespaceHit, show (specToken ns).span.start = a.span.start.val from lo,
    show (specToken localName).span.stop = b.span.stop.val from hi]
  refine full.push_node_spec grow h32 ?_ rfl tokens
  rw [full.decodeNode, ite_eq_left bounds]
  simp only [ha, hb]
  rfl

theorem namespace_pair_spec {src : Full.Read.Input} {s : full.Parser} {ctx : Initial.Context}
    {ns colon localName : token.Token} {pos : Nat} (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .jsxTag = .ok (specToken ns))
    (hc : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes ns.span.stop.val .normal = .ok (specToken colon))
    (hn : Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes colon.span.stop.val .jsxTag = .ok (specToken localName)) :
    namespace_pair s (full.project ctx) ns colon localName ⦃ r out => full.NodePost src.bytes s r out
      (Full.jsxNamespaceHit ctx pos (specToken ns) (specToken colon) (specToken localName)) ⦄ := by
  have lo := (reader.scanned_bounds (x := ns) hs).1
  have mid := (Full.Read.scan_valid (src := src) hc).1.1.bounds.1
  have last := (Full.Read.scan_valid (src := src) hn).1.1.bounds
  have bounds : ns.span.start.val ≤ localName.span.stop.val ∧ localName.span.stop.val ≤ src.length :=
    ⟨Nat.le_trans lo (Nat.le_trans mid last.1), last.2⟩
  unfold namespace_pair
  apply WP.spec_bind (record_name (src := src) (ctx := ctx) (x := ns) h h32 hs)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨ext, pair_error post⟩
  | Ok a =>
    obtain ⟨_, _, _, hit, left, first⟩ := post
    cases hit
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    have hv := ext.2.1
    step with trace.Trace.push_entries t.log colon hv as ⟨r, log, hl⟩
    rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv', _, ht⟩
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨ext, Or.inr (hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from hv))⟩
    simp only [Std.bind_ok]
    have app := full.Extends.append_log (s := t) hv' ht
    apply WP.spec_bind (record_name (src := src) (s := { t with log }) (ctx := ctx) (x := localName) hv' h32 hn)
    rintro ⟨r, out⟩ ⟨more, post⟩
    have grow := app.trans more
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨ext.trans grow, pair_error post⟩
    | Ok b =>
      obtain ⟨_, _, _, hit, right, tokens⟩ := post
      cases hit
      simp
      refine publish_pair (ns := ns) (colon := colon) (localName := localName) (ctx := ctx)
        (left.grow grow) right bounds (ext.trans grow) h32 ?_
      simpa [ht, first] using tokens

end seedbed_typescript.parser.jsx_word
