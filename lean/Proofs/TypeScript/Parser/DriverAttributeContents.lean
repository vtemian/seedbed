import Proofs.TypeScript.Parser.DriverCommaTail
import Proofs.TypeScript.Parser.DriverImportToken
import Proofs.TypeScript.Parser.DriverYieldLex
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.import_attributes

open Spec.TypeScript

abbrev entries (src : reader.Input) (ctx : Initial.Context) (depth : Nat) :=
  Full.Read.run (Full.incremental Full.driverRules) src.spec depth .attribute_entry ctx

theorem contents_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (a : Bool) (left : text.Span) (tr : Initial.Derivation)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t) (lo : left.start.val ≤ left.stop.val)
    (hi : left.stop.val ≤ src.spec.bytes.length)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ tr.observed) :
    contents src t q (s.log.live, a) left ⦃ k => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.prependReply tr (Full.attributeContents src.spec ctx
        (entries src ctx q.depth.val) a left.start.val left.stop.val))) k t ⦄ := by
  unfold contents Full.attributeContents
  apply WP.spec_bind (reader.scan_doc_spec src left.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ext.1, ← hm] at hs
  rw [← hs]
  cases item with
  | Err err =>
    simp only [failed, WP.spec_ok]
    exact Delivers.done ⟨ext, rfl⟩
  | Ok x =>
    simp only [specScan, yield_expression.preceding_line_break_eq, list.begin_eq, Std.bind_ok]
    let head : list.Head := ⟨s.log.live, left.start, q.depth, q.context,
      ⟨⟨left.stop, left.stop⟩, alloc.vec.Vec.new full.NodeId, false⟩⟩
    have valid := list.Head.Valid.initial src.spec t s.log.live left.start q.depth
      q.context left.stop lo hi
    exact comma.tail_spec src s t (.Attributes a (specToken x).precedingLineBreak) head ctx
      (Full.emptyArrayItems left.stop.val) tr q.depth.val
      (src.spec.bytes.length - left.stop.val + 1) h ih hm hc rfl rfl ext valid ht
      (Nat.lt_succ_self _) h32

theorem colon_spec (src : reader.Input) [src.Fresh] (s t : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (a : Bool) (pos : Usize) (tr : Initial.Derivation)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val)
    (ext : full.Extends s t)
    (ht : trace.view t.log.entries = trace.view s.log.entries ++ tr.observed) :
    colon src t q (s.log.live, a) pos ⦃ k u => Delivers src (q.depth.val + 1)
      (nodePost src s (Initial.prependReply tr (Full.attributeColon src.spec ctx
        (entries src ctx q.depth.val) a pos.val))) k u ⦄ := by
  unfold colon Full.attributeColon
  apply WP.spec_bind (import_token.take_spec src t pos .Colon .Required ctx
    (hm.trans (congrArg specMode ext.1.symm)) ext.2.1 True.intro)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [import_token.Mode.read, show specTokenKind .Colon = .colon by rfl] at post
  have grow := ext.trans more
  cases r with
  | Err e =>
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow, ?_⟩
    cases e
    case Miss => exact False.elim (Full.import_required_noMiss post.2)
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok delim =>
    obtain ⟨_, _, middle, hit, ⟨_, rfl, _⟩, seen⟩ := post
    rw [hit, Full.import_bind_hit, Full.prependReply_append]
    apply WP.spec_bind (import_token.take_spec src u delim.stop .LeftBrace .Required ctx
      (hm.trans (congrArg specMode grow.1.symm)) grow.2.1 True.intro)
    rintro ⟨r, v⟩ ⟨extra, post⟩
    simp only [import_token.Mode.read, show specTokenKind .LeftBrace = .leftBrace by rfl] at post
    have advanced := grow.trans extra
    cases r with
    | Err e =>
      simp only [failed, Std.bind_ok]
      erw [WP.spec_ok]
      apply Delivers.done
      refine ⟨advanced, ?_⟩
      cases e
      case Miss => exact False.elim (Full.import_required_noMiss post.2)
      case TooLarge => exact post
      all_goals rw [post]; rfl
    | Ok left =>
      obtain ⟨_, _, last, hit', ⟨span, rfl, lo, _, hi⟩, endLog⟩ := post
      rw [hit', Full.import_bind_hit, Full.prependReply_append, span]
      apply WP.spec_bind (contents_spec src s v q ctx a left ((tr.append middle).append last)
        hm hc h h32 ih advanced lo hi (by simp [endLog, seen, ht, Initial.Derivation.append]))
      intro next started
      rw [WP.spec_ok]
      exact started

end seedbed_typescript.parser.driver.import_attributes
