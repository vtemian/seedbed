import Proofs.TypeScript.Parser.Property
import Proofs.TypeScript.Parser.Call
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.postfix

open Spec.TypeScript Spec.TypeScript.Initial

theorem suffix_spec (src : Slice U8) (s : Parser) (base : Parsed) (depth : Usize)
    (v : Node) (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (hb : NodeRel (specSource src) s base v) (ih : ExpressionSpec src depth) :
    suffix src s base depth ⦃ r out => SuffixPost (specSource src) true v s r out
      (suffixReply (specSource src) (.root (specMode s.mode)) depth.val base.span.stop.val) ⦄ := by
  unfold suffix suffixReply
  step as ⟨saved, hs⟩
  subst saved
  step with property_spec src s base depth v h h32 hb as ⟨r, u, hu⟩
  apply Post.choice (Parser.parser_finish_spec
    (hu.mark .left_hand_side "property" base.span.stop.val) h)
  · intro r t hn
    cases r with
    | Ok => rfl
    | Err e => cases e <;> first | contradiction | rfl
  intro t ht vt ha
  rw [← ht]
  apply WP.spec_mono (call_spec src t base depth v vt h32 ⟨hb.1, hb.2.grow ha⟩ ih)
  rintro ⟨_, _⟩ hp
  apply Post.mark
  exact hp

end seedbed_typescript.parser.postfix
