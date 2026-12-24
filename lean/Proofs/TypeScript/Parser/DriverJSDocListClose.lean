import Proofs.TypeScript.Parser.DriverJSDocBounds
import Proofs.TypeScript.Parser.DriverChoice
import Proofs.TypeScript.Parser.DriverTypeClose
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsdoc_parameters

open Spec.TypeScript

abbrev listPost (src : reader.Input) (s : full.Parser) (first : Initial.Derivation)
    (answer : Initial.Reply Full.Delimited) :=
  relatedPost (dispatch.DelimitedValue src.spec) s (Initial.prependReply first answer)

theorem close_spec (src : reader.Input) (s t : full.Parser) (head : list.Head) (endPos : Usize)
    (ctx : Initial.Context) (items : Initial.Items Full.Node) (first : Initial.Derivation)
    (depth : Nat) (hm : ctx.mode = specMode t.mode) (hc : head.context = full.project ctx)
    (ext : full.Extends s t) (valid : head.Valid src.spec t items)
    (ready : Closing src.spec t head items endPos)
    (ht : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    close src t head endPos ⦃ next u => Delivers src (depth + 1)
      (listPost src s first (Full.jsdocListClose src.spec ctx head.start.val items)) next u ⦄ := by
  have cursor : items.span.stop = head.items.span.stop.val := congrArg Span.stop valid.rel.span
  have probe : head.context.type_probe = ctx.flags.typeProbe := by rw [hc]; rfl
  simp only [close, listPost, probe, Full.jsdocListClose, cursor]
  apply WP.spec_bind (type_close.read_spec src t head.items.span.stop .RightParen ctx hm
    ext.2.1 ready.bound)
  rintro ⟨r, u⟩ ⟨more, post⟩
  simp only [show specTokenKind .RightParen = .rightParen by rfl] at post
  have grow := ext.trans more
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
    obtain ⟨right, p, last, hit, ⟨endEq, rfl, le, bound⟩, seen⟩ := post
    rw [hit]
    simp only [endEq]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨grow, _, _, _, rfl, ⟨_, _, rfl, ?_⟩, ?_⟩
    · exact Closing.result (src := src.spec) ready more le bound
    · simp [seen, ht, Initial.Derivation.append]

end seedbed_typescript.parser.driver.jsdoc_parameters
