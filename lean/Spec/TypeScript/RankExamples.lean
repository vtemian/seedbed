import Spec.TypeScript.Progress

namespace Spec.TypeScript.Initial.RankExamples

private abbrev Tokens (_ : Rule) := Token

private def ranks : Ranks where
  rank := fun
    | .file => 2
    | .statement => 1
    | _ => 0
  strict := fun r => decide (r = .statement)
  levels := 3
  bound := by intro r; cases r <;> decide

private def tokenGrammar : Grammar Tokens
  | .file => some (.map Prod.snd (.seq (.many (.ref .statement)) (.ref .expression)))
  | .statement => some (.map Prod.snd (.seq (.ref .expression) (.tok .normal .semicolon)))
  | .expression => some (.peek .normal)
  | _ => none

example (r : Rule) : ranks.checked tokenGrammar r = true := by cases r <;> decide +kernel

private def token (kind : TokenKind) (start stop : Nat) : Token :=
  ⟨kind, ⟨start, stop⟩, [], .normal, .plain⟩

example : run tokenGrammar (ascii ";;") 3 .file (.root .ts) 0 =
    .hit (token .eof 2 2) 2 ⟨[token .semicolon 0 1, token .semicolon 1 2], []⟩ := by decide +kernel
example : run tokenGrammar [] 3 .file (.root .ts) 0 =
    .hit (token .eof 0 0) 0 {} := by decide +kernel
example : run tokenGrammar (ascii ";") 2 .file (.root .ts) 0 = .fail .exhausted := by decide +kernel

private def nullableLoop : Grammar Tokens
  | .file => some (.map Prod.snd (.seq (.many (.ref .expression)) (.ref .expression)))
  | r => tokenGrammar r

example : ranks.checked nullableLoop .file = false := by decide +kernel
example : run nullableLoop [] 2 .file (.root .ts) 0 = .fail .noProgress := by decide +kernel

private def lookCycle : Grammar Tokens
  | .statement => some (.map Prod.snd (.seq (.look (.ref .statement)) (.tok .normal .semicolon)))
  | r => tokenGrammar r

example : ranks.checked lookCycle .statement = false := by decide +kernel
example : run lookCycle (ascii ";") 3 .statement (.root .ts) 0 = .fail .exhausted := by decide +kernel

private def allStrict : Ranks := { ranks with strict := fun _ => true }
private def flat : Ranks where
  rank := fun _ => 0
  strict := ranks.strict
  levels := 1
  bound := by intro; decide

example : allStrict.checked tokenGrammar .expression = false := by decide +kernel
example : flat.checked tokenGrammar .statement = false := by decide +kernel
example : flat.checked tokenGrammar .file = false := by decide +kernel

end Spec.TypeScript.Initial.RankExamples
