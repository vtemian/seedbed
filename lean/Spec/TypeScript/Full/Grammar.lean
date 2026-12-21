import Spec.TypeScript.Closed
import Spec.TypeScript.Full.Rules.Atoms
import Spec.TypeScript.Progress

namespace Spec.TypeScript.Full

open Initial (Grammar Insertion Ranks SemicolonSite Terminator insertion)

def written {r : Rule} (label : Alternative r) : Body r Terminator :=
  .tag label (.map (fun t => .written t.span) (.tok .normal .semicolon))

def inserted {r : Rule} (label : Alternative r) (site : SemicolonSite) (why : Insertion) :
    Body r Terminator :=
  .tag label (.map (fun (p, _) => .inserted p why)
    (.seq .here (.guard (fun _ t => decide (insertion site t = some why)) (.peek .normal))))

def automaticSemicolon : Body .automatic_semicolon Terminator :=
  .choice (inserted ⟨"eof", by decide⟩ .statement .eof)
    (.choice (inserted ⟨"close_brace", by decide⟩ .statement .closeBrace)
      (inserted ⟨"line_break", by decide⟩ .statement .lineBreak))

def terminator : Body .terminator Terminator :=
  .choice (written ⟨"explicit", by decide⟩)
    (.tag ⟨"automatic", by decide⟩ (.ref .automatic_semicolon))

def doWhileTerminator : Body .do_while_terminator Terminator :=
  .choice (.tag ⟨"ordinary", by decide⟩ (.ref .terminator))
    (inserted ⟨"same_line", by decide⟩ .doWhile .doWhile)

def forSeparator : Body .for_separator Terminator := written ⟨"explicit", by decide⟩

def grammar : Grammar Value
  | .terminator => some terminator
  | .automatic_semicolon => some automaticSemicolon
  | .do_while_terminator => some doWhileTerminator
  | .for_separator => some forSeparator
  | .literal => some literal
  | .identifier_reference => some identifierReference
  | .binding_identifier => some bindingIdentifier
  | .label_identifier => some labelIdentifier
  | .property_identifier => some propertyIdentifier
  | .private_name => some privateName
  | .this_expression => some thisExpression
  | .super_keyword => some superKeyword
  | .super_expression => some superExpression
  | .import_head => some importHead
  | .identifier_or_keyword => some identifierOrKeyword
  | .meta_property => some metaProperty
  | .primary_expression => some primaryExpression
  | .property_name => some propertyName
  | _ => none

def ranks : Ranks where
  rank := fun
    | .do_while_terminator => 2
    | .terminator | .super_expression | .identifier_or_keyword => 1
    | .primary_expression | .property_name => 1
    | _ => 0
  strict := fun
    | .terminator | .automatic_semicolon | .do_while_terminator => false
    | _ => true
  levels := 3
  bound := by intro r; cases r <;> decide

theorem grammar_checked (r : Rule) : ranks.checked grammar r = true := by
  cases r <;> decide +kernel

theorem grammar_closed : Initial.Graph.closed grammar (fun r => (grammar r).isSome) = true := by
  decide +kernel

end Spec.TypeScript.Full
