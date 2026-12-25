import Proofs.TypeScript.Parser.DriverNamedProperty
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.named_signature

open Spec.TypeScript
open signature (calls)

variable {src : reader.Input} {s t : full.Parser} {head : Head} {ctx : Initial.Context}
  {key : Full.Node} {question : Option Full.Node} {first : Initial.Derivation}

private theorem selected {d : Nat} {answer : Initial.Reply Full.Node} {k : Step}
    (label : String) (pos : Nat)
    (h : Delivers src d (nodePost src s (Initial.prependReply first answer)) k t) :
    Delivers src d (nodePost src s (Initial.prependReply first
      (Initial.markReply .named_signature label pos answer))) k t := by
  cases answer with
  | fail => exact h
  | hit v q tr =>
    apply h.mono
    rintro r u ⟨ext, post⟩
    refine ⟨ext, ?_⟩
    cases r with
    | Ok value =>
      obtain ⟨n, stop, last, hit, rel, tokens⟩ := post
      cases hit
      exact ⟨v, q, first.append { tr with marks := ⟨.named_signature, label, pos, q⟩ :: tr.marks },
        rfl, rel, by simpa using tokens⟩
    | Err err =>
      cases err with
      | Pending => cases post.2
      | Parse e =>
        cases e
        case Miss => cases post.2
        case TooLarge => exact post
        all_goals cases post

theorem select_spec [src.Fresh] (h : Ready src s t head ctx key question first) (kind : token.TokenKind) :
    select t head kind ⦃ next => Delivers src (head.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.namedSelect src.spec
        ctx head.q.pos.val (calls src head.q.depth) key question (specTokenKind kind)))) next t ⦄ := by
  simp only [select, Full.namedSelect, signature.ahead_eq, Std.bind_ok]
  cases Full.signatureAhead (specTokenKind kind) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact selected _ _ (property_spec h)
  | true =>
    simp only [↓reduceIte, h.saved]
    apply WP.spec_mono (signature.tail_spec src s t head.q (.Method head.key.id head.question)
      head.key.span.start ctx (fun ts ps ty p => Full.NamedTail.build ctx key question
        (.method ts ps ty p)) first h.mode h.context h.valid h.width h.children h.ext h.tokens
      (.method h.rel.2.2 (congrArg Span.start h.rel.2.1) h.marker) h.lo)
    intro k started
    exact selected _ _ started

end seedbed_typescript.parser.driver.named_signature
