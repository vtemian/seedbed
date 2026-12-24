import Proofs.TypeScript.Parser.DriverYieldLex
import Proofs.TypeScript.Parser.FullModifierWord
import Proofs.TypeScript.Parser.FullNames
import Spec.TypeScript.Full.ArrowDecisionRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow_probe

open Spec.TypeScript

def Decision.decode : Decision → Full.ArrowDecision
  | .Declined => .declined
  | .Possible => .possible
  | .Definite => .definite

def encode : Full.ArrowDecision → Decision
  | .declined => .Declined
  | .possible => .Possible
  | .definite => .Definite

theorem decode_encode (d : Full.ArrowDecision) : (encode d).decode = d := by cases d <;> rfl

theorem property_eq (k : token.TokenKind) :
    name_role.NameRole.Property.accepts k =
      ok (Initial.NameRole.property.accepts (specTokenKind k)) := by
  obtain ⟨_, eq, rfl⟩ := file.result_of_spec (name_role.NameRole.accepts_spec .Property k)
  exact eq

theorem name_eq (ctx : Initial.Context) (k : token.TokenKind) :
    «name» (full.project ctx) k = ok (Full.arrowName ctx (specTokenKind k)) := by
  have role : name_role.NameRole.Ordinary.accepts k =
      ok (Initial.NameRole.ordinary.accepts (specTokenKind k)) := by
    obtain ⟨_, eq, rfl⟩ := file.result_of_spec (name_role.NameRole.accepts_spec .Ordinary k)
    exact eq
  simp only [«name», role, primary.permits_reference_eq, Std.bind_ok, Full.arrowName]
  cases Initial.NameRole.ordinary.accepts (specTokenKind k) <;> rfl

private theorem is_modifier_eq (k : token.TokenKind) :
    is_modifier k = ok (Full.arrowModifier (specTokenKind k)) := by
  simp only [is_modifier, kind_ne, modifier.modifier_kind_eq, Std.bind_ok]
  cases k <;> rfl

theorem empty_eq (k : token.TokenKind) :
    empty k = ok (encode (if specTokenKind k == .arrow || specTokenKind k == .colon ||
        specTokenKind k == .leftBrace then .definite else .declined)) := by
  cases k <;> simp only [empty, Std.bind_ok] <;> rfl

theorem other_eq (k : token.TokenKind) :
    other k = ok (encode (match specTokenKind k with
      | .leftBrace | .leftBracket => .possible
      | .ellipsis => .definite
      | _ => .declined)) := by
  cases k <;> simp only [other, kind_eq, Std.bind_ok] <;> rfl

private theorem after_question_eq (after : Option token.TokenKind) :
    after_question after = ok ((after.map specTokenKind).any
      (fun k => k == .colon || k == .comma || k == .equal || k == .rightParen)) := by
  cases after with
  | none => rfl
  | some k => cases k <;> rfl

private def nameTail (next : TokenKind) (after : Option TokenKind) : Full.ArrowDecision :=
  match next with
  | .colon => .definite
  | .question =>
    if after.any (fun k => k == .colon || k == .comma || k == .equal || k == .rightParen)
      then .definite else .declined
  | .comma | .equal | .rightParen => .possible
  | _ => .declined

private theorem name_tail_eq (next : token.TokenKind) (after : Option token.TokenKind) :
    name_tail next after = ok (encode (nameTail (specTokenKind next) (after.map specTokenKind))) := by
  simp only [name_tail, kind_eq, after_question_eq, Std.bind_ok, nameTail]
  cases next <;> simp only [Std.bind_ok] <;> try rfl
  cases (after.map specTokenKind).any
    (fun k => k == .colon || k == .comma || k == .equal || k == .rightParen) <;> rfl

theorem named_eq (ctx : Initial.Context) (first next : token.TokenKind)
    (after : Option token.TokenKind) :
    named (full.project ctx) first next after = ok (encode (Full.arrowNameDecision ctx
      (specTokenKind first) (specTokenKind next) (after.map specTokenKind))) := by
  change named (full.project ctx) first next after = ok (encode
    (if Full.arrowModifier (specTokenKind first) && Full.arrowName ctx (specTokenKind next) then
      if specTokenKind next == .kwAs then .declined else .definite
    else if specTokenKind first != .kwThis && !Full.arrowName ctx (specTokenKind first) then .declined
    else nameTail (specTokenKind next) (after.map specTokenKind)))
  simp only [named, is_modifier_eq, name_eq, kind_eq, kind_ne, name_tail_eq, Std.bind_ok,
    show specTokenKind .KwAs = .kwAs by rfl, show specTokenKind .KwThis = .kwThis by rfl]
  cases Full.arrowModifier (specTokenKind first) <;>
    cases Full.arrowName ctx (specTokenKind next) <;>
    cases Full.arrowName ctx (specTokenKind first) <;>
    by_cases self : specTokenKind first = .kwThis <;>
    by_cases castName : specTokenKind next = .kwAs <;>
    simp [self, castName, encode]

private theorem valid_bound_eq (bound : Option token.TokenKind) :
    valid_bound bound = ok ((bound.map specTokenKind).any
      (fun k => k != .equal && k != .greater && k != .slash)) := by
  cases bound with
  | none => rfl
  | some k => cases k <;> simp only [valid_bound, Std.bind_ok] <;> rfl

theorem type_tail_eq (next : token.TokenKind) (bound : Option token.TokenKind) :
    type_tail next bound =
      ok (encode (Full.tsxArrowDecision (specTokenKind next) (bound.map specTokenKind))) := by
  simp only [type_tail, kind_eq, valid_bound_eq, Std.bind_ok, Full.tsxArrowDecision]
  cases next <;> simp only [Std.bind_ok] <;> try rfl
  cases (bound.map specTokenKind).any (fun k => k != .equal && k != .greater && k != .slash) <;> rfl

end seedbed_typescript.parser.driver.arrow_probe
