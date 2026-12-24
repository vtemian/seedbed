import Proofs.TypeScript.Parser.DriverClassReady
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_definition

open Spec.TypeScript

variable {src : Slice U8} {s t u : full.Parser} {header : Header} {ctx : Initial.Context}
  {v : Full.ClassLead} {pos stop : Nat} {first tr : Initial.Derivation}
  {bases : Option (Initial.Items Full.Node)}

private def kind (a : Header) (clauses : Option full.Items) (ms : full.Items) : full.Kind :=
  if a.lead.expression then
    .ClassExpression a.lead.mods a.name a.params clauses ms
  else .ClassDeclaration a.name a.params clauses ms

private def node (a : Header) (clauses : Option full.Items) (members : full.Items)
    (last : Usize) : full.Node :=
  ⟨⟨a.lead.start, last⟩, a.lead.q.context, kind a clauses members⟩

private theorem published {clauses : Option full.Items} {members : full.Items}
    {body : Full.Delimited} {last : Usize} (h : Ready src s t header ctx v last.val first)
    (related : Related src t clauses bases) (bodyEnd : body.span.stop = last.val)
    (ms : full.ItemsRel (specSource src) t members body.items members.span.stop.val) :
    let n := node header clauses members last
    let a := v.node ctx bases body
    full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val) n = some a ∧
      a.span = specSpan n.span := by
  dsimp only
  have limits : (node header clauses members last).span.start.val ≤
      (node header clauses members last).span.stop.val ∧
      (node header clauses members last).span.stop.val ≤ (specSource src).length :=
    ⟨h.lo, h.hi⟩
  have front := h.front
  have ident := h.ident
  have ps := h.params
  have beginAt := h.start
  unfold Related at front ps related
  unfold Ident at ident
  rw [full.decodeNode, ite_eq_left limits]
  cases he : header.lead.expression with
  | false =>
    have none := h.declared he
    have beginKw : v.kw.span.start = header.lead.start.val := by
      simpa [none, initial] using beginAt
    simp only [node, kind, he, Bool.false_eq_true, ↓reduceIte, h.context, full.resolveClass,
      ident, ps, related, ms.2, Full.ClassLead.node, Full.Node.classHead, h.expression,
      none, Full.classApply, bodyEnd, beginKw, specSpan]
    exact ⟨rfl, rfl⟩
  | true =>
    have span :
        (if let some xs := v.mods then Full.modifiedSpan xs ⟨v.kw.span.start, body.span.stop⟩
          else ⟨v.kw.span.start, body.span.stop⟩) =
        (⟨header.lead.start.val, last.val⟩ : Span) := by
      rw [← beginAt, bodyEnd]
      cases v.mods <;> rfl
    simp only [node, kind, he, ↓reduceIte, h.context, full.resolveClass, front, ident, ps,
      related, ms.2, Full.ClassLead.node, Full.Node.classHead, h.expression, specSpan]
    cases hm : v.mods <;>
      simp only [hm, Full.classApply, Full.classExpressionModifiers, Full.Node.inContext] at span ⊢
    all_goals rw [span]; exact ⟨rfl, rfl⟩

private theorem finish_spec {clauses : Option full.Items}
    (h : Ready src s t header ctx v pos first) (related : Related src t clauses bases)
    (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (dispatch.DelimitedValue (specSource src)) t r u
      (calls src header.lead .class_body (Full.classScope ctx) pos)) :
    finish u header clauses r ⦃ next out => Delivers src (header.lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first
        (Initial.bindReply (Initial.cutReply v.cut
          (calls src header.lead .class_body (Full.classScope ctx) pos)) fun body q =>
          .hit (v.node ctx bases body) q {}))) next out ⦄ := by
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [finish, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e <;> simp only [finish, failed, Std.bind_ok, WP.spec_ok] <;> apply Delivers.done
      all_goals refine ⟨grow, ?_⟩
      case Miss => rw [post.2, h.cut]; rfl
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨body, _, tr, hit, ⟨span, items, rfl, rel⟩, seen⟩ := post
    have low := (Initial.run_hit_le hit).trans rel.cursor.le
    have current := h.push (tr := tr) more low rel.bound seen
    have endAt : body.span.stop = span.stop.val := congrArg Span.stop rel.outer
    obtain ⟨hd, hs⟩ := published current
      (full.resolveOptionalItems_grow related more.2.2.1) endAt rel.inner
    rw [hit, rel.cursor, Full.import_cut_hit, Full.import_bind_hit, Full.prependReply_append]
    have step := driver.publish_spec (s := u) more.2.1 h.width hd hs
    have done : finish u header clauses (.Ok (.Delimited span items)) =
        publish u (node header clauses items span.stop) := by
      cases he : header.lead.expression <;> simp only [finish, node, kind, he,
        Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    rw [done]
    apply WP.spec_mono step
    rintro ⟨next, out⟩ ⟨ext, same, (⟨rfl, size⟩ | ⟨p, rfl, rel⟩)⟩
    · exact Delivers.done ⟨grow.trans ext, Or.inl size⟩
    apply Delivers.done
    refine ⟨grow.trans ext, _, _, _, rfl, ⟨p, rfl, rel⟩, ?_⟩
    simp [same, seen, h.tokens, Initial.Derivation.append]

theorem members_spec {pos : Usize} {items : Option full.Items}
    (h : Ready src s t header ctx v pos.val first)
    (clauses : Related src t items bases) :
    members src t header items pos ⦃ next => Delivers src (header.lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.classMembers
        (specSource src) ctx pos.val (calls src header.lead) v bases))) next t ⦄ := by
  rw [members, Full.classMembers, Full.classGate]
  apply WP.spec_bind (scanner.scan_correct src pos .Normal t.mode)
  intro item hs
  have hm : (Full.classScope ctx).mode = specMode t.mode := h.mode
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err =>
    erw [WP.spec_ok]
    exact Delivers.done ⟨h.ext, rfl⟩
  | Ok x =>
    simp only [specScan, kind_ne, Std.bind_ok, show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .LeftBrace = .leftBrace by rfl]
    by_cases brace : specTokenKind x.kind = .leftBrace
    case neg =>
      simp only [ite_eq_right brace, ↓reduceIte, failed, WP.spec_ok]
      exact Delivers.done ⟨h.ext, rfl⟩
    simp only [ite_eq_left brace, Bool.false_eq_true, ↓reduceIte, h.context, body_context_eq,
      Std.bind_ok, WP.spec_ok, Initial.bindReply_pure]
    let child : full.Request := ⟨pos, header.lead.q.depth, full.project (Full.classScope ctx)⟩
    apply Delivers.call (Nat.lt_succ_self _)
      (h.children t child (.Delimited .ClassBody) (Full.classScope ctx) rfl hm rfl h.ext.2.1)
    intro r out post
    simp only [driver.resume, resume_class, resume]
    exact finish_spec h clauses out r post

end seedbed_typescript.parser.driver.class_definition
