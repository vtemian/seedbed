import Proofs.TypeScript.Parser.DriverAnnotation
import Proofs.TypeScript.Parser.DriverCursorRead
import Spec.TypeScript.Full.IncrementalGrowth
import Spec.TypeScript.Full.TypeOperatorRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_operator

open Spec.TypeScript

theorem boundary_eq (k : token.TokenKind) (s : Full.TypeSeries) :
    boundary k s.isIntersection =
      ok (Full.constituentBoundary s (specTokenKind k)) := by
  cases s <;> cases k <;> simp only [boundary, annotation.boundary_eq, kind_eq, Std.bind_ok] <;> rfl

structure Prefix (src : reader.Input) (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (x : token.Token) : Prop where
  mode : ctx.mode = specMode t.mode
  context : q.context = full.project ctx
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src q.depth.val
  ext : full.Extends s t
  tokens : t.log.entries = s.log.entries ++ [trace.blank x]
  lower : q.pos.val ≤ x.span.stop.val
  bounds : x.span.start.val ≤ x.span.stop.val ∧ x.span.stop.val ≤ src.spec.bytes.length

def header (s : full.Parser) (q : full.Request) (x : token.Token)
    (op : full.TypeOperator) : Head := ⟨q.context, s.log.live, x.span, op⟩

abbrev child (q : full.Request) (x : token.Token) := { q with pos := x.span.stop }

abbrev read (src : reader.Input) (q : full.Request) (ctx : Initial.Context) (x : token.Token) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val
    .type_operator ctx x.span.stop.val

variable {src : reader.Input} {s t : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {x : token.Token}

theorem Prefix.finish_spec [src.Fresh] (a : Prefix src s t q ctx x) (op : full.TypeOperator)
    (u : full.Parser) (item : cursor.Read) (value : Full.Node) (tr : Initial.Derivation)
    (more : full.Extends t u) (ok : item.Valid src.spec x.span.stop.val u value item.stop.val)
    (tokens : trace.view u.log.entries = trace.view t.log.entries ++ tr.observed) :
    finish u (header s q x op) item ⦃ next out => Delivers src (q.depth.val + 1)
      (cursorPost src q.pos.val s (Full.typeOperatorFinish ctx q.pos.val op.decode (specToken x)
        (.hit value item.stop.val tr))) next out ⦄ := by
  have rel := ok.node_rel
  let node : full.Node :=
    ⟨⟨x.span.start, item.node.span.stop⟩, q.context, .TypeOperator op item.node.id⟩
  let result := op.decode.node (specSpan node.span) (Full.Flags.ofContext ctx) value
  have limits := rel.2.2.bounds
  rw [rel.2.1] at limits
  have bounds : node.span.start.val ≤ node.span.stop.val ∧
      node.span.stop.val ≤ src.spec.bytes.length := ⟨a.bounds.1.trans ok.lo, limits.2⟩
  have means := rel.2.2
  unfold full.Means at means
  have decode : full.decodeNode src.spec (full.decode src.spec u.nodes.val) node =
      some result := by
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [node, a.context, means]
    rfl
  have eq : op.decode.node ⟨(specToken x).span.start, value.span.stop⟩
      (Full.Flags.ofContext ctx) value = result := by rw [rel.2.1]; rfl
  simp only [Full.typeOperatorFinish, Initial.cutReply, eq]
  unfold finish
  apply WP.spec_mono (cursor.publish_spec (n := node) more.2.1 a.wide decode rfl
    (a.lower.trans ok.lo) ok.gap ok.bound)
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
  · exact Delivers.done ⟨(a.ext.trans more).trans grow, Or.inl size⟩
  apply Delivers.done
  refine ⟨(a.ext.trans more).trans grow, _, _, _, rfl, built, ?_⟩
  simp [same, tokens, a.tokens]

theorem Prefix.request_spec [src.Fresh] (a : Prefix src s t q ctx x) (op : full.TypeOperator) :
    Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s (Full.typeOperatorFinish ctx q.pos.val
      op.decode (specToken x) (read src q ctx x)))
      (.Call (.Node .TypeOperator) (child q x) (.Types (.Operand (header s q x op)))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (a.children t (child q x) (.Node .TypeOperator) ctx rfl a.mode a.context a.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec x.span.stop.val) t r u (read src q ctx x) at post
  obtain ⟨more, reply⟩ := post
  have grow := a.ext.trans more
  rw [resume, resume_type]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_operand, header]
      exact cursor_pending_spec a.valid grow (by rw [reply.2]; rfl)
    | Parse e =>
      cases e <;> simp only [after_operand, failed, Std.bind_ok, WP.spec_ok]
      all_goals
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case Miss => rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
  | Ok value =>
    obtain ⟨v, _, tr, hit, ok, tokens⟩ := reply
    have progress := Full.Read.incremental_progress (r := .type_operator) rfl a.bounds.2 hit
    obtain ⟨item, unpacked, valid⟩ := cursor.unpack_spec ok progress.1.le
    rw [hit, valid.end_eq]
    simp only [after_operand, unpacked, Std.bind_ok]
    exact a.finish_spec op u item v tr more
      ⟨rfl, valid.node_rel, valid.lo, valid.gap, valid.bound⟩ tokens

theorem Prefix.operand_spec [src.Fresh] (a : Prefix src s t q ctx x) (op : full.TypeOperator) :
    operand src t (header s q x op) (child q x) ⦃ next out => Delivers src (q.depth.val + 1)
      (cursorPost src q.pos.val s (Full.typeOperatorFinish ctx q.pos.val op.decode (specToken x)
        (Full.constituentReply src.spec ctx x.span.stop.val .intersection
          (read src q ctx x)))) next out ⦄ := by
  have probe : (child q x).context.type_probe = ctx.flags.typeProbe := by
    simp only [a.context]
    rfl
  rw [operand, Full.constituentReply, probe]
  cases ctx.flags.typeProbe with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact a.request_spec op
  | true =>
    simp only [↓reduceIte]
    apply WP.spec_bind (reader.scan_doc_spec src x.span.stop .TypeDelimiter t.mode)
    intro item hs
    simp only [specGoal, ← a.mode] at hs
    rw [← hs]
    cases item with
    | Err =>
      simp only [failed, Std.bind_ok, WP.spec_ok]
      exact Delivers.done ⟨a.ext, rfl⟩
    | Ok next =>
      have test := boundary_eq next.kind .intersection
      change boundary next.kind true =
        ok (Full.constituentBoundary .intersection (specTokenKind next.kind)) at test
      simp only [specScan, test, Std.bind_ok,
        show (specToken next).kind = specTokenKind next.kind by rfl]
      cases Full.constituentBoundary .intersection (specTokenKind next.kind) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact a.request_spec op
      | true =>
        simp only [↓reduceIte]
        apply WP.spec_bind (annotation.missing_spec src.spec t (child q x)
          ctx a.context a.ext.2.1 a.wide a.bounds.2)
        rintro ⟨result, u⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
        · erw [WP.spec_ok]
          exact Delivers.done ⟨a.ext.trans more, Or.inl size⟩
        have stop : x.span.stop.val = p.span.stop.val := built.1
        have final := a.finish_spec op u ⟨p, p.span.stop⟩ (Full.Node.missingType ctx x.span.stop.val)
          {} more (cursor.Read.Valid.node ⟨rfl, built.2⟩ stop.le) (by simp [same])
        rw [← stop] at final
        exact final

end seedbed_typescript.parser.driver.type_operator
