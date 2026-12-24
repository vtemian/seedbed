import Spec.TypeScript.Full.Grammar

namespace Spec.TypeScript.Full.TerminatorExamples

open Initial (run Reply Terminator)

private def statement (text : String) (mode : Mode := .ts) (depth : Nat := 2) : Reply Terminator :=
  run grammar (Initial.ascii text) depth .terminator (.root mode) 1

example : statement "x\n;" =
    .hit (.written ⟨2, 3⟩) 3
      ⟨[⟨.semicolon, ⟨2, 3⟩, [⟨.lineTerminator, ⟨1, 2⟩⟩], .normal, .plain⟩],
       [⟨.terminator, "explicit", 1, 3⟩]⟩ := by decide +kernel

example : statement "x\n" .tsx =
    .hit (.inserted 1 .eof) 1
      ⟨[], [⟨.terminator, "automatic", 1, 1⟩, ⟨.automatic_semicolon, "eof", 1, 1⟩]⟩ := by
  decide +kernel

example : statement "x\r\n}" =
    .hit (.inserted 1 .closeBrace) 1
      ⟨[], [⟨.terminator, "automatic", 1, 1⟩, ⟨.automatic_semicolon, "close_brace", 1, 1⟩]⟩ := by
  decide +kernel

example : run grammar [120, 47, 42, 0, 10, 42, 47, 121] 2 .terminator (.root .ts) 1 =
    .hit (.inserted 1 .lineBreak) 1
      ⟨[], [⟨.terminator, "automatic", 1, 1⟩, ⟨.automatic_semicolon, "line_break", 1, 1⟩]⟩ := by
  decide +kernel

example : statement "x y" = .fail .miss := by decide +kernel
example : run grammar [10, 59] 1 .automatic_semicolon (.root .tsx) 0 = .fail .miss := by decide +kernel

private def afterLoop (text : String) : Reply Terminator :=
  run grammar (Initial.ascii text) 3 .do_while_terminator (.root .tsx) 1

example : afterLoop ")\ny" =
    .hit (.inserted 1 .lineBreak) 1
      ⟨[], [⟨.do_while_terminator, "ordinary", 1, 1⟩, ⟨.terminator, "automatic", 1, 1⟩,
        ⟨.automatic_semicolon, "line_break", 1, 1⟩]⟩ := by decide +kernel

example : afterLoop ") y" =
    .hit (.inserted 1 .doWhile) 1 ⟨[], [⟨.do_while_terminator, "same_line", 1, 1⟩]⟩ := by
  decide +kernel

example : run grammar (Initial.ascii "x ;") 1 .for_separator (.root .ts) 1 =
    .hit (.written ⟨2, 3⟩) 3
      ⟨[⟨.semicolon, ⟨2, 3⟩, [⟨.space, ⟨1, 2⟩⟩], .normal, .plain⟩],
       [⟨.for_separator, "explicit", 1, 3⟩]⟩ := by decide +kernel

example : run grammar [10, 121] 1 .for_separator (.root .ts) 0 = .fail .miss := by decide +kernel
example : run grammar [] 1 .for_separator (.root .tsx) 0 = .fail .miss := by decide +kernel
example : statement "x/*" = .fail (.lexical ⟨.unterminatedComment, 3⟩) := by decide +kernel
example : run grammar [0] 2 .terminator (.root .ts) 0 =
    .fail (.lexical ⟨.unexpectedByte, 0⟩) := by decide +kernel
example : statement "x" .ts 1 = .fail .exhausted := by decide +kernel
example : run grammar [] 2 .do_while_terminator (.root .tsx) 0 = .fail .exhausted := by
  decide +kernel

private def afterMember (text : String) : Reply Terminator :=
  run grammar (Initial.ascii text) 3 .type_member_terminator (.root .tsx) 1

example : afterMember ")\n," =
    .hit (.written ⟨2, 3⟩) 3
      ⟨[⟨.comma, ⟨2, 3⟩, [⟨.lineTerminator, ⟨1, 2⟩⟩], .normal, .plain⟩],
       [⟨.type_member_terminator, "comma", 1, 3⟩]⟩ := by decide +kernel

example : afterMember ") ;" =
    .hit (.written ⟨2, 3⟩) 3
      ⟨[⟨.semicolon, ⟨2, 3⟩, [⟨.space, ⟨1, 2⟩⟩], .normal, .plain⟩],
       [⟨.type_member_terminator, "semicolon", 1, 3⟩, ⟨.terminator, "explicit", 1, 3⟩]⟩ := by
  decide +kernel

private def insertedMember (reason : Initial.Insertion) (label : String) : Reply Terminator :=
  .hit (.inserted 1 reason) 1
    ⟨[], [⟨.type_member_terminator, "semicolon", 1, 1⟩, ⟨.terminator, "automatic", 1, 1⟩,
      ⟨.automatic_semicolon, label, 1, 1⟩]⟩

example : afterMember ")\n" = insertedMember .eof "eof" := by decide +kernel
example : afterMember ")\n}" = insertedMember .closeBrace "close_brace" := by decide +kernel
example : afterMember ")/*\n*/()" = insertedMember .lineBreak "line_break" := by decide +kernel
example : afterMember ") ()" = .fail .miss := by decide +kernel

end Spec.TypeScript.Full.TerminatorExamples
