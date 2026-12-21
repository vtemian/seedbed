import Spec.TypeScript.Closed
import Spec.TypeScript.Full.Rules.Names
import Spec.TypeScript.Progress

namespace Spec.TypeScript.Full

open Initial (Grammar Form Insertion Items Ranks SemicolonSite Terminator insertion)

structure Delimited where
  span : Span
  items : Items Node

abbrev Value (r : Rule) := Initial.ResultKind.interpret Node Delimited (Initial.resultKind r)

abbrev Body (r : Rule) := Form Value r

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
  | _ => none

def ranks : Ranks where
  rank := fun
    | .do_while_terminator => 2
    | .terminator => 1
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
