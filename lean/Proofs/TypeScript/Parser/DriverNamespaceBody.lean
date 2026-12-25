import Proofs.TypeScript.Parser.DriverNamespaceTail
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.named_space

open Spec.TypeScript

private theorem begin_spec {src : reader.Input} [src.Fresh] {s t : full.Parser} {q : full.Request}
    {ctx : Initial.Context} {item : type_declaration.Lead} {v : Token × Full.Node}
    {tr : Initial.Derivation} (ns : Bool) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (ih : Children src q.depth.val) (ext : full.Extends s t)
    (valid : item.Valid src.spec s q t v item.pos.val)
    (seen : trace.view t.log.entries = trace.view s.log.entries ++ tr.observed) :
    begin item ns ⦃ next => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.prependReply tr
        (Full.namespaceRest src.spec ctx item.pos.val
          (Full.Read.run (Full.incremental Full.driverRules) src.spec q.depth.val)
          ns v [] (src.spec.bytes.length - item.pos.val + 1)))) next t ⦄ := by
  have req := valid.request
  subst q
  let head : Head := ⟨item, ns, alloc.vec.Vec.new full.Parsed, item.pos⟩
  have ready : Ready src s t head ctx v [] tr :=
    ⟨hm.trans (congrArg specMode ext.1.symm), hc, h, h32, ih, ext, valid, .empty,
      Nat.zero_le _, Nat.le_refl _, valid.hi, seen⟩
  exact ready.tail_spec _ (Nat.lt_succ_self _)

theorem start_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next out => Delivers src (q.depth.val + 1)
      (nodePost src s (Full.Read.run (Full.incremental Full.driverRules)
        src.spec (q.depth.val + 1) .namespace_body ctx q.pos.val)) next out ⦄ := by
  rw [start, Full.run_incremental_namespace_body _ rfl]
  apply WP.spec_bind (type_declaration.head_any_spec src s q .KwModule ctx hm hc h h32)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [show specTokenKind .KwModule = .kwModule by rfl] at post
  cases r with
  | Ok item =>
    obtain ⟨v, _, tr, hit, valid, seen⟩ := post
    rw [Full.namespaceReply_module hit, valid.cursor]
    apply WP.spec_bind (begin_spec false hm hc h h32 ih ext (item := item) (v := v)
      (valid.cursor ▸ valid) (tr := tr) seen)
    intro k go
    rw [WP.spec_ok]
    exact Delivers.tagged .namespace_body "module" q.pos.val go
  | Err err =>
    cases err
    case Miss =>
      have saved : t.log.live = s.log.live := by
        apply UScalar.eq_of_val_eq
        rw [← trace.Trace.entries_length ext.2.1, ← trace.Trace.entries_length h, post.1]
      rw [Full.namespaceReply_fallback post.2, Full.namespaceTry]
      apply WP.spec_bind (type_declaration.head_any_spec src t q .KwNamespace ctx
        (hm.trans (congrArg specMode ext.1.symm)) hc ext.2.1 h32)
      rintro ⟨r, u⟩ result
      obtain ⟨more, reply⟩ := full.Post.retry ext post.1 result
      simp only [show specTokenKind .KwNamespace = .kwNamespace by rfl] at reply
      cases r with
      | Err e =>
        simp only [failed, Std.bind_ok]
        erw [WP.spec_ok]
        refine Delivers.tagged _ _ _ ?_
        apply Delivers.done
        refine ⟨more, ?_⟩
        cases e
        case Miss => exact ⟨reply.1, by rw [reply.2]; rfl⟩
        case TooLarge => exact reply
        all_goals rw [reply]; rfl
      | Ok item =>
        obtain ⟨v, _, tr, hit, valid, seen⟩ := reply
        rw [hit, valid.cursor, Full.import_bind_hit]
        have start : item.Valid src.spec s q u v item.pos.val :=
          ⟨valid.request, valid.saved.trans saved, valid.first, valid.ident, rfl, valid.lo, valid.hi⟩
        apply WP.spec_bind (begin_spec true hm hc h h32 ih more start (tr := tr) seen)
        intro k go
        rw [WP.spec_ok]
        exact Delivers.tagged .namespace_body "namespace" q.pos.val go
    all_goals
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨ext, ?_⟩
    case TooLarge => exact post
    all_goals rw [Full.namespaceReply, Full.namespaceTry, post]; rfl

end seedbed_typescript.parser.driver.named_space
