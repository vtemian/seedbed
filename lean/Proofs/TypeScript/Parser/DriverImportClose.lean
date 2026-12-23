import Proofs.TypeScript.Parser.DriverImportTail
import Proofs.TypeScript.Parser.DriverImportOptions
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.import_body

open Spec.TypeScript

abbrev closing (src : Slice U8) (ctx : Initial.Context) (kw : Token) (arg : Full.Node)
    (attrs : Option Full.Node) (pos : Nat) :=
  Initial.bindReply (Full.typeCloseReply (specSource src) ctx pos .rightParen)
    fun _ stop => .hit (kw, arg, attrs) stop {}

abbrev deliver (src : Slice U8) (ctx : Initial.Context) (depth origin : Nat)
    (first : Initial.Derivation) (a : Initial.Reply (Token × Full.Node × Option Full.Node)) :=
  Initial.bindReply (Initial.markReply .import_type_body "parentheses" origin
    (Initial.prependReply first a)) fun (kw, arg, attrs) q =>
      Full.importTypeTailReply (specSource src) ctx
        (Initial.run (Full.incremental Full.driverRules) (specSource src) depth)
        kw.span.start arg attrs q

structure Ready (src : Slice U8) (s t : full.Parser) (lead : Lead) (ctx : Initial.Context)
    (kw : Token) (first : Initial.Derivation) (pos : Usize) : Prop where
  mode : ctx.mode = specMode t.mode
  context : lead.q.context = full.project ctx
  valid : s.log.Valid
  wide : U32.max < Usize.max
  children : Children src lead.q.depth.val
  saved : lead.saved = s.log.live
  ext : full.Extends s t
  start : kw.span.start = lead.start.val
  bounds : lead.start.val ≤ pos.val ∧ pos.val ≤ (specSource src).length
  tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens

variable {src : Slice U8} {s t : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {kw : Token} {first : Initial.Derivation} {pos : Usize}

theorem Ready.advance (h : Ready src s t lead ctx kw first pos) (u : full.Parser)
    (stop : Usize) (last : Initial.Derivation) (more : full.Extends t u)
    (lo : pos.val ≤ stop.val) (hi : stop.val ≤ (specSource src).length)
    (seen : u.log.tokens.map specToken = t.log.tokens.map specToken ++ last.tokens) :
    Ready src s u lead ctx kw (first.append last) stop :=
  ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.valid, h.wide, h.children, h.saved,
    h.ext.trans more, h.start, ⟨h.bounds.1.trans lo, hi⟩,
    by simp [seen, h.tokens, Initial.Derivation.append]⟩

theorem Ready.close_spec (h : Ready src s t lead ctx kw first pos) (origin : Nat)
    (i : full.NodeId) (j : Option full.NodeId) (arg : Full.Node) (attrs : Option Full.Node)
    (means : full.Means (specSource src) t i arg)
    (opt : full.resolveOptional (full.decode (specSource src) t.nodes.val) j = some attrs) :
    close src t lead (i, j) pos ⦃ next u => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (deliver src ctx lead.q.depth.val origin first
        (closing src ctx kw arg attrs pos.val))) next u ⦄ := by
  unfold close deliver closing
  rw [show lead.q.context.type_probe = ctx.flags.typeProbe by rw [h.context]; rfl]
  apply WP.spec_bind (type_close.read_spec src t pos .RightParen ctx h.mode h.ext.2.1 h.bounds.2)
  rintro ⟨r, u⟩ ⟨more, post⟩
  have grow := h.ext.trans more
  simp only [show specTokenKind .RightParen = .rightParen by rfl] at post
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow, ?_⟩
    cases e
    case Miss => exact False.elim (Full.typeCloseReply_committed post.2)
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok stop =>
    obtain ⟨_, _, last, hit, ⟨_, rfl, lo, hi⟩, seen⟩ := post
    rw [hit, Full.import_bind_hit, Initial.prependReply, Initial.prependReply, Initial.markReply,
      Full.import_bind_hit]
    simp only [h.start]
    let tr := first.append (last.append {})
    let marked := { tr with marks :=
      ⟨.import_type_body, "parentheses", origin, stop.val⟩ :: tr.marks }
    let head : import_tail.Head := ⟨lead.saved, { lead.q with pos := stop }, lead.start, i, j⟩
    have ready : import_tail.Ready src s u head ctx arg attrs marked :=
      ⟨h.mode.trans (congrArg specMode more.1.symm), h.context, h.valid, h.wide, h.children,
        h.saved, grow, ⟨h.bounds.1.trans lo, hi⟩, means.grow more.2.2.1,
        arrow.optional_grow (t := u) opt more.2.2.1,
        by simp [seen, h.tokens, marked, tr, Initial.Derivation.append]⟩
    exact ready.start_spec

end seedbed_typescript.parser.driver.import_body
