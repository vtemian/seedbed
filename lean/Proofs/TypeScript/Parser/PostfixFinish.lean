import Proofs.TypeScript.Parser.IsJsx
import Proofs.TypeScript.Parser.Suffix
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.postfix

open Spec.TypeScript Spec.TypeScript.Initial

def finishLeft (root : Parsed) (result : Parser × Parsed × error.ParseError) :
    Computation Parsed := do
  let (t, p, e) := result
  match e with
  | .Miss =>
    if p.span.stop != root.span.stop then
      let b ← is_jsx t root.id
      if b then ok (.Err .Miss, t) else ok (.Ok p, t)
    else ok (.Ok p, t)
  | .Lexical _ => ok (.Err e, t)
  | .SyntaxError _ => ok (.Err e, t)
  | .Exhausted => ok (.Err .Exhausted, t)
  | .TooLarge => ok (.Err .TooLarge, t)

theorem finish_left_spec {src : Source} {s t : Parser} {root p : Parsed} {v x : Node}
    (hm : t.mode = s.mode) (hv : t.log.Valid) (ha : s.arena.nodes.val <+: t.arena.nodes.val)
    (ht : t.log.tokens = s.log.tokens) (hr : NodeRel src t root v) (hx : NodeRel src t p x) :
    finishLeft root (t, p, .Miss) ⦃ r out => NodeBodyPost src s r out
      (suffixesReply v x (.hit [] p.span.stop.val {})) ⦄ := by
  have hit : NodeBodyPost src s (.Ok p) t (.hit x p.span.stop.val {}) :=
    ⟨hm, hv, ha, by simp [ht], x, {}, rfl, hx, by simp [ht]⟩
  by_cases he : p.span.stop.val = root.span.stop.val
  · simp [finishLeft, suffixesReply, hx.1, hr.1, specSpan, he, bindReply]
    rw [← he]
    exact hit
  · simp [finishLeft, suffixesReply, hx.1, hr.1, specSpan, he]
    step with is_jsx_spec hr.2 as ⟨b, hb⟩
    subst b
    cases isJsx v <;> simp [bindReply]
    · exact hit
    · exact ⟨hm, hv, ha, by simp [ht], by simp, rfl⟩

end seedbed_typescript.parser.postfix
