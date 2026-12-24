import Proofs.TypeScript.Parser.DriverTypeDeclarationHead
import Proofs.TypeScript.Parser.DriverEnumTail
import Proofs.TypeScript.Parser.DriverCut
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.enumeration

open Spec.TypeScript

theorem start_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (ih : Children src q.depth.val) :
    start src s q ⦃ next u => Delivers src (q.depth.val + 1) (nodePost src s
      (Initial.run (Full.incremental Full.driverRules) (specSource src)
        (q.depth.val + 1) .enum_declaration ctx q.pos.val)) next u ⦄ := by
  rw [start, Full.run_incremental_enum_declaration _ rfl, Full.enumDeclarationReply]
  apply WP.spec_bind (type_declaration.head_spec src s q .KwEnum ctx hm hc h h32 (by decide))
  rintro ⟨r, t⟩ ⟨ext, post⟩
  simp only [show specTokenKind .KwEnum = .kwEnum by rfl] at post
  cases r with
  | Err e =>
    cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok]
    all_goals apply Delivers.tagged
    all_goals apply Delivers.done
    all_goals refine ⟨ext, ?_⟩
    case Miss => exact ⟨post.1, by rw [post.2]; rfl⟩
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok lead =>
    obtain ⟨v, _, first, hit, valid, seen⟩ := post
    have mode := hm.trans (congrArg specMode ext.1.symm)
    rw [hit, valid.cursor, Full.import_bind_hit, Full.enumBraces]
    apply WP.spec_bind (type_close.required_spec src t lead.pos .LeftBrace ctx mode ext.2.1)
    rintro ⟨left, u⟩ ⟨more, result⟩
    simp only [show specTokenKind .LeftBrace = .leftBrace by rfl] at result
    have grow := ext.trans more
    cases left with
    | Err e =>
      cases e <;> simp only [failed, Std.bind_ok] <;> erw [WP.spec_ok]
      all_goals apply Delivers.tagged
      all_goals apply Delivers.done
      all_goals refine ⟨grow, ?_⟩
      case Miss => exact False.elim (Full.import_required_noMiss result.2)
      case TooLarge => exact result
      all_goals rw [result]; rfl
    | Ok stop =>
      obtain ⟨_, _, tr, leftHit, ⟨_, rfl, advance, bound⟩, tokens⟩ := result
      have initial := list.Head.Valid.initial (specSource src) u lead.saved lead.start q.depth
        q.context stop (valid.lo.trans advance) bound
      let fuel := (specSource src).length - stop.val + 1
      have recorded : u.log.tokens.map specToken =
          s.log.tokens.map specToken ++ (first.append tr).tokens := by
        simp [tokens, seen, Initial.Derivation.append]
      rw [leftHit, Full.import_bind_hit, Full.prependReply_append, Full.enumContents, valid.first]
      simp only [list.begin_eq, Std.bind_ok]
      apply WP.spec_bind (tail_spec src s u _ ctx _ (first.append tr) lead.ident v.2
        (valid.grow more).ident q.depth.val fuel h32 h ih hm hc rfl valid.saved grow initial
        recorded (Nat.lt_succ_self _))
      intro k delivered
      rw [WP.spec_ok]
      exact Delivers.tagged .enum_declaration "enum" q.pos.val delivered

end seedbed_typescript.parser.driver.enumeration
