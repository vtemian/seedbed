import Proofs.TypeScript.Parser.FullSpecifierPart
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.specifier

open Spec.TypeScript

theorem attempt_spec (src : reader.Input) [src.Fresh] (s : full.Parser) (q : full.Request)
    (typed aliased : Bool) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode)
    (hc : q.context = full.project ctx) (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    attempt src s q typed aliased ⦃ r out => full.Post (PartRel (specSource src.src)) s r out
      (Full.Read.partReply src.spec ctx q.pos.val q.depth.val typed aliased) ⦄ := by
  unfold attempt
  step as ⟨saved, hs⟩
  subst saved
  apply WP.spec_bind (part_spec src s q typed aliased ctx hm hc h h32)
  rintro ⟨r, t⟩ ⟨ext, post⟩
  cases r with
  | Ok _ =>
    simp
    exact ⟨ext, post⟩
  | Err e =>
    cases e with
    | Miss =>
      simp
      step with trace.Trace.rollback_entries h ext.2.1 ext.2.2.2 as ⟨log, hv, _, ht⟩
      exact ⟨⟨ext.1, hv, ext.2.2.1, by simp [ht]⟩, ht, post⟩
    | Lexical _ | SyntaxError _ | Exhausted | TooLarge =>
      simp
      exact ⟨ext, post⟩

end seedbed_typescript.parser.specifier
