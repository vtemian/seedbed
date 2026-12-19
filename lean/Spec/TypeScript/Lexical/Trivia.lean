import Spec.TypeScript.Lexical.Run
import Spec.TypeScript.Token

namespace Spec.TypeScript

def beforeLine (b : Nat) (bs : Source) : Bool :=
  (lineTerminatorSequence (b :: bs) 0).isNone

def beforeClose (b : Nat) (bs : Source) : Bool :=
  (matchBytes (b :: bs) 0 [42, 47]).isNone

def blockComment (src : Source) (pos body : Nat) : Except Diagnostic (Option Trivia) :=
  let first := runEnd (fun b bs => beforeClose b bs && beforeLine b bs) src body
  let close := runEnd beforeClose src first
  match matchBytes src close [42, 47] with
  | none => .error ⟨.unterminatedComment, close⟩
  | some stop => .ok (some ⟨.blockComment (first < close), ⟨pos, stop⟩⟩)

def comment (src : Source) (pos : Nat) : Except Diagnostic (Option Trivia) :=
  match matchBytes src pos [47, 47] with
  | some body => .ok (some ⟨.lineComment, ⟨pos, runEnd beforeLine src body⟩⟩)
  | none =>
    match matchBytes src pos [47, 42] with
    | some body => blockComment src pos body
    | none => .ok none

namespace Initial

def space (b : Nat) : Bool := b == 9 || b == 11 || b == 12 || b == 32

def triviaStep (src : Source) (pos : Nat) : Except Diagnostic (Option Trivia) :=
  match lineTerminatorSequence src pos with
  | some stop => .ok (some ⟨.lineTerminator, ⟨pos, stop⟩⟩)
  | none =>
    let stop := runEnd (fun b _ => space b) src pos
    if pos < stop then .ok (some ⟨.space, ⟨pos, stop⟩⟩)
    else comment src pos

example : triviaStep [120, 9, 11, 12, 32, 13] 1 =
    .ok (some ⟨.space, ⟨1, 5⟩⟩) := by rfl

example : triviaStep [13, 10, 32] 0 =
    .ok (some ⟨.lineTerminator, ⟨0, 2⟩⟩) := by rfl

example : triviaStep [47, 47, 0, 226, 128, 169] 0 =
    .ok (some ⟨.lineComment, ⟨0, 3⟩⟩) := by rfl

example : triviaStep [47, 42, 42, 47, 10] 0 =
    .ok (some ⟨.blockComment false, ⟨0, 4⟩⟩) := by rfl

example : triviaStep [47, 42, 226, 128, 168, 42, 47, 42, 47] 0 =
    .ok (some ⟨.blockComment true, ⟨0, 7⟩⟩) := by rfl

example : triviaStep [47, 42, 47] 0 = .error ⟨.unterminatedComment, 3⟩ := by rfl
example : triviaStep [47, 120, 47] 0 = .ok none := by rfl
example : triviaStep [] 0 = .ok none := by rfl

end Initial
end Spec.TypeScript
