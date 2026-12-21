import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.NameExamples

open Initial (Context Reply ascii run)

private def probe (r : Rule) (text : String) (ctx : Context := .root .ts) (pos : Nat := 0) :=
  run grammar (ascii text) 1 r ctx pos

private abbrev Result := Reply (Kind × Span × Flags)

private def result : Reply Node → Result
  | .fail reason => .fail reason
  | .hit n stop tr => .hit (n.kind, n.span, n.flags) stop tr

private def name (r : Rule) (token : TokenKind) (span : Span) (flags : Flags := {})
    (escapes : TokenFlags := .plain) (pos : Nat := 0) (leading : List Trivia := []) : Result :=
  .hit (.identifier, span, flags) span.stop
    ⟨[⟨token, span, leading, .normal, escapes⟩], [⟨r, "name", pos, span.stop⟩]⟩

private def active := (Context.root .tsx).enter (.functionBody .asyncGenerator)
private def both : Flags := { awaitContext := true, yieldContext := true }

example : result (probe .identifier_reference "await") =
    name .identifier_reference .kwAwait ⟨0, 5⟩ := by decide +kernel
example : result (probe .label_identifier "yield:") =
    name .label_identifier .kwYield ⟨0, 5⟩ := by decide +kernel
example : result (probe .identifier_reference "await" active) = .fail .miss := by decide +kernel
example : result (probe .identifier_reference "yield" active) = .fail .miss := by decide +kernel
example : result (probe .label_identifier "await" active) = .fail .miss := by decide +kernel
example : result (probe .label_identifier "yield" active) = .fail .miss := by decide +kernel
example : result (probe .binding_identifier "await" active) =
    name .binding_identifier .kwAwait ⟨0, 5⟩ both := by decide +kernel
example : result (probe .binding_identifier "yield" active) =
    name .binding_identifier .kwYield ⟨0, 5⟩ both := by decide +kernel
example : result (probe .identifier_reference "let" ((Context.root .ts).enter .strict)) =
    name .identifier_reference .kwLet ⟨0, 3⟩ := by decide +kernel
example : result (probe .property_identifier "x.class" (.root .tsx) 2) =
    name .property_identifier .kwClass ⟨2, 7⟩ (pos := 2) := by decide +kernel
example : result (probe .property_identifier " \\u0069f") =
    name .property_identifier .kwIf ⟨1, 8⟩ (escapes := ⟨true, false⟩)
      (leading := [⟨.space, ⟨0, 1⟩⟩]) := by decide +kernel
example : result (probe .binding_identifier "class") = .fail .miss := by decide +kernel
example : result (probe .identifier_reference "\\u{61}") =
    name .identifier_reference .identifier ⟨0, 6⟩ (escapes := ⟨false, true⟩) := by decide +kernel
example : result (probe .private_name "#if") =
    .hit (.privateIdentifier, ⟨0, 3⟩, {}) 3
      ⟨[⟨.privateIdentifier, ⟨0, 3⟩, [], .normal, .plain⟩], [⟨.private_name, "hash", 0, 3⟩]⟩ := by
  decide +kernel
example : result (probe .property_identifier "#if") = .fail .miss := by decide +kernel
example : result (probe .private_name "x") = .fail .miss := by decide +kernel
example : result (probe .private_name "#1") = .fail (.lexical ⟨.unexpectedByte, 0⟩) := by
  decide +kernel

end Spec.TypeScript.Full.NameExamples
