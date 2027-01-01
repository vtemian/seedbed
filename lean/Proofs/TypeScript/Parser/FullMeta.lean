import Proofs.TypeScript.Parser.FullProperty
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.keyword_head

open Spec.TypeScript

private theorem meta_decode {src : Source} {t : full.Parser} {ctx : Initial.Context}
    {first : token.Token} {p : full.Parsed} {v : Full.Node} {stop : Nat}
    (rel : full.NodeRel src t p v stop)
    (bounds : first.span.start.val ≤ stop ∧ stop ≤ src.length)
    {key : TokenKind} (hk : key ∈ [TokenKind.kwNew, .kwImport])
    (keyEq : specTokenKind first.kind = key) :
    full.decodeNode src (full.decode src t.nodes.val)
      ⟨{ first.span with stop := p.span.stop }, full.project ctx, .MetaProperty first.kind p.id⟩ =
        some (.inContext ctx ⟨first.span.start.val, v.span.stop⟩ .metaProperty
          (.token key hk (.child v .nil))) := by
  obtain ⟨rfl, hv, child⟩ := rel
  unfold full.Means at child
  have casesKey : key = .kwNew ∨ key = .kwImport := by simpa using hk
  rcases casesKey with rfl | rfl <;>
    simp [full.decodeNode, bounds, child, full.decodeMeta, keyEq, full.fullFlags_project,
      hv, Full.Node.inContext, specSpan]

private theorem meta_publish {s t : full.Parser} {src : Source} {ctx : Initial.Context}
    {first dot : token.Token} {p : full.Parsed} {v : Full.Node} {stop : Nat}
    {tr : Initial.Derivation} (rel : full.NodeRel src t p v stop)
    (bounds : first.span.start.val ≤ stop ∧ stop ≤ src.length)
    {key : TokenKind} (hk : key ∈ [TokenKind.kwNew, .kwImport])
    (keyEq : specTokenKind first.kind = key) (grow : full.Extends s t)
    (h32 : U32.max < Usize.max) (pos : Nat) (label : String)
    (tokens : trace.view t.log.entries = trace.view s.log.entries ++
      Full.HintReport.atom (specToken first) ++ Full.HintReport.atom (specToken dot) ++ tr.observed) :
    full.Parser.push t ⟨{ first.span with stop := p.span.stop }, full.project ctx,
        .MetaProperty first.kind p.id⟩ ⦃ r out =>
      full.NodePost src s r out (Full.metaFinish ctx pos label key hk (specToken first)
        (specToken dot) (.hit v stop tr)) ⦄ := by
  have decode := meta_decode (ctx := ctx) (first := first) rel bounds hk keyEq
  have hs := rel.1
  subst stop
  rw [Full.metaFinish]
  refine full.push_node_spec grow h32 decode ?_ (by simpa using tokens)
  rw [rel.2.1]
  rfl

private theorem meta_error {s t out : full.Parser} {e : error.ParseError} {ctx : Initial.Context}
    {label : String} {pos : Nat} {key : TokenKind} {hk : key ∈ [TokenKind.kwNew, .kwImport]}
    {first dot : Token} {answer : Initial.Reply Full.Node}
    (noMiss : answer ≠ .fail .miss) (post : full.FailurePost t out e answer) :
    full.FailurePost s out e (Full.metaFinish ctx pos label key hk first dot answer) := by
  cases e
  case Miss => exact False.elim (noMiss post.2)
  case TooLarge => exact post
  all_goals rw [post]; rfl

private theorem meta_tail_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (first : token.Token) (label : String) (key : TokenKind)
    (hk : key ∈ [TokenKind.kwNew, .kwImport]) (keyEq : specTokenKind first.kind = key)
    (lo : first.span.start.val ≤ first.span.stop.val) :
    meta_tail src s q first ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.metaTail src.spec (Full.Read.run Full.grammar src.spec q.depth.val)
        ctx q.pos.val label key hk (specToken first)) ⦄ := by
  unfold meta_tail Full.Read.metaTail
  step as ⟨item, hi⟩
  simp only [specGoal, Full.Read.scan] at hi
  rw [hm, show (specToken first).span.stop = first.span.stop.val by rfl, ← hi]
  cases item with
  | Err e =>
    simp only [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok dot =>
    have bounds := (Full.Read.scan_valid (src := src.spec) (mode := specMode s.mode)
      (goal := .normal) (pos := first.span.stop.val) (t := specToken dot) hi.symm).1.1.bounds
    simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, specScan,
      show specTokenKind .Dot = .dot by rfl,
      show (specToken dot).kind = specTokenKind dot.kind by rfl]
    by_cases hd : specTokenKind dot.kind = .dot
    · simp only [ite_eq_left hd]
      step with trace.Trace.push_entries s.log first h as ⟨r, l, hl⟩
      rcases hl with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨.refl h, Or.inr (hmax ▸ (show s.log.live.val ≤ s.log.slots.val.length from h))⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      have ext := full.Extends.append_log (s := s) hv ht
      step with trace.Trace.push_entries l dot hv as ⟨r, l', hl⟩
      rcases hl with ⟨rfl, heq, hmax⟩ | ⟨rfl, hv', _, ht'⟩
      · subst l'
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨ext, Or.inr (hmax ▸ (show l.live.val ≤ l.slots.val.length from hv))⟩
      simp only [Std.bind_ok]
      have ext' := ext.trans (full.Extends.append_log (s := { s with log := l }) hv' ht')
      apply WP.spec_bind (read_required_property_spec src { s with log := l' }
        { q with pos := dot.span.stop } ctx hm hc hv' h32)
      rintro ⟨r, t⟩ ⟨extendsState, post⟩
      have grow := ext'.trans extendsState
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨grow, meta_error (Full.Read.requiredProperty_committed _) post⟩
      | Ok p =>
        obtain ⟨v, stop, tr, hit, rel, tokens⟩ := post
        change Full.Read.requiredPropertyReply src.spec ctx dot.span.stop.val
          (Full.Read.run Full.grammar src.spec q.depth.val .identifier_or_keyword ctx
            dot.span.stop.val) = .hit v stop tr at hit
        have progress := Full.Read.identifier_or_keyword_progress (Full.Read.requiredProperty_hit hit)
        have span := Nat.le_trans lo (Nat.le_trans bounds.1 progress.1.le)
        simp [show (specToken dot).span.stop = dot.span.stop.val by rfl]
        rw [hit, hc]
        refine meta_publish (ctx := ctx) (tr := tr) (first := first) (dot := dot) rel
          ⟨span, progress.2⟩ hk keyEq grow h32 q.pos.val label ?_
        simpa [ht', ht] using tokens
    · simp only [ite_eq_right hd, WP.spec_ok]
      exact ⟨.refl h, rfl, rfl⟩

theorem read_meta_property_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_meta_property src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.run Full.grammar src.spec q.depth.val .meta_property ctx q.pos.val) ⦄ := by
  unfold read_meta_property
  split
  next =>
    rw [WP.spec_ok, show q.depth.val = 0 by scalar_tac]
    exact ⟨.refl h, rfl⟩
  next =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show q.depth.val ≠ 0 by scalar_tac)
    rw [hd, Full.Read.run_meta_property, Full.Read.metaPropertyReply, hm]
    step as ⟨item, hi⟩
    simp only [specGoal, Full.Read.scan] at hi
    rw [← hi]
    cases item with
    | Err e =>
      simp only [WP.spec_ok]
      exact ⟨.refl h, rfl⟩
    | Ok first =>
      have lo := (reader.scanned_bounds (x := first) hi.symm).1
      simp only [kind_eq, Std.bind_ok, decide_eq_true_eq, specScan,
        show (specToken first).kind = specTokenKind first.kind by rfl,
        show specTokenKind .KwNew = .kwNew by rfl, show specTokenKind .KwImport = .kwImport by rfl]
      by_cases hn : specTokenKind first.kind = .kwNew
      · simp only [ite_eq_left hn]
        step as ⟨i, hi⟩
        have eq : d = i.val := by scalar_tac
        rw [eq]
        exact meta_tail_spec src s { q with depth := i } ctx hm hc h h32 first "new" .kwNew
          (by decide) hn lo
      simp only [ite_eq_right hn]
      by_cases hk : specTokenKind first.kind = .kwImport
      · simp only [ite_eq_left hk]
        step as ⟨i, hi⟩
        have eq : d = i.val := by scalar_tac
        rw [eq]
        exact meta_tail_spec src s { q with depth := i } ctx hm hc h h32 first "import" .kwImport
          (by decide) hk lo
      simp only [ite_eq_right hk, WP.spec_ok]
      exact ⟨.refl h, rfl, rfl⟩

theorem parse_meta_property_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    parse_meta_property src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Initial.run Full.grammar (specSource src) q.depth.val .meta_property ctx q.pos.val) ⦄ := by
  rw [parse_meta_property]
  simpa only [reader.Input.run_plain] using
    read_meta_property_spec ⟨src, none, none, none⟩ s q ctx hm hc h h32

end seedbed_typescript.parser.keyword_head
