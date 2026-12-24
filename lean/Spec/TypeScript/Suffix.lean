import Spec.TypeScript.Combinators
import Spec.TypeScript.Cost

namespace Spec.TypeScript.Initial

section
variable {α β : Type} {Out : Rule → Type} {r : Rule}
variable (src : Source) (call : Call Out) (ctx : Context) (pos : Nat)
variable (allow : Context → α → Bool) (head : Form Out r α) (tail : Form Out r β)

theorem eval_suffix :
    eval src call ctx pos (.suffix allow head tail) =
      bindReply (eval src call ctx pos head) (fun x q =>
        if allow ctx x then
          bindReply (optReply q (eval src call ctx q tail)) (fun y last => .hit (x, y) last {})
        else .hit (x, none) q {}) := by
  rw [eval]
  cases eval src call ctx pos head with
  | fail => rfl
  | hit x q first =>
    cases h : allow ctx x with
    | false => simp [bindReply, h, Derivation.append]
    | true =>
      cases ht : eval src call ctx q tail with
      | fail reason => cases reason <;> simp [bindReply, optReply, h, ht, Derivation.append]
      | hit => simp [bindReply, optReply, h, ht, Derivation.append]

theorem eval_suffix_skip {x q first}
    (hit : eval src call ctx pos head = .hit x q first) (skip : allow ctx x = false) :
    eval src call ctx pos (.suffix allow head tail) = .hit (x, none) q first := by
  rw [eval, hit]
  simp [skip]

theorem suffix_requests_skip (charge : Cost.Charge) {x q first}
    (hit : eval src call ctx pos head = .hit x q first) (skip : allow ctx x = false) :
    Cost.requests src call charge ctx pos (.suffix allow head tail) =
      Cost.requests src call charge ctx pos head := by
  rw [Cost.requests, hit]
  simp [skip]

end

section
variable {α β : Type} {Out : Rule → Type} {r : Rule}
  {src : Source} {call : Call Out} {ctx : Context} {pos stop : Nat} {tr : Derivation}
  {allow : Context → α → Bool} {head : Form Out r α} {tail : Form Out r β} {x : α} {y : β}

theorem eval_suffix_some :
    eval src call ctx pos (.suffix allow head tail) = .hit (x, some y) stop tr ↔
      ∃ q first rest, eval src call ctx pos head = .hit x q first ∧ allow ctx x = true ∧
        eval src call ctx q tail = .hit y stop rest ∧ tr = first.append rest := by
  rw [eval]
  cases eval src call ctx pos head with
  | fail => simp
  | hit v q first =>
    cases h : allow ctx v <;> cases ht : eval src call ctx q tail with
    | fail reason => cases reason <;> simp [h, ht, and_assoc] <;> grind
    | hit => simp [h, ht, and_assoc] <;> grind

theorem eval_suffix_none :
    eval src call ctx pos (.suffix allow head tail) = .hit (x, none) stop tr ↔
      eval src call ctx pos head = .hit x stop tr ∧
        (allow ctx x = false ∨ eval src call ctx stop tail = .fail .miss) := by
  rw [eval]
  cases eval src call ctx pos head with
  | fail => simp
  | hit v q first =>
    cases h : allow ctx v <;> cases ht : eval src call ctx q tail with
    | fail reason => cases reason <;> simp [h, ht, and_assoc] <;> grind
    | hit => simp [h, ht, and_assoc] <;> grind

end

namespace SuffixExamples

private abbrev Tokens (_ : Rule) := Token
private abbrev Probe := Form Tokens .statement

private def test (text : String) (tail : Probe Token) :
    Sum Failure (Option TokenKind × Nat × List TokenKind) :=
  let term := Form.suffix (fun _ x => x.kind == .identifier) (.name .normal .ordinary) tail
  match eval (ascii text) (fun _ _ _ => .fail .exhausted) (.root .ts) 0 term with
  | .fail reason => .inl reason
  | .hit (_, y) pos trace => .inr (y.map Token.kind, pos, trace.tokens.map Token.kind)

example : test "as" (.ref .statement) = .inr (none, 2, [.kwAs]) := by decide +kernel
example : test "a" (.ref .statement) = .inl .exhausted := by decide +kernel
example : test "a" (tok .semicolon) = .inr (none, 1, [.identifier]) := by decide +kernel
example : test "a" (.cut (tok .semicolon)) = .inl (.syntaxError 1) := by decide +kernel
example : test "a ;" (tok .semicolon) =
    .inr (some .semicolon, 3, [.identifier, .semicolon]) := by decide +kernel

end SuffixExamples
end Spec.TypeScript.Initial
