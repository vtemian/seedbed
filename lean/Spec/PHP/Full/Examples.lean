import Spec.PHP.Full.Rules
import Spec.PHP.Full.Replay

namespace Spec.PHP.Full

example : grammar.terminal 260 = some 21 := by decide +kernel
example : grammar.terminal 43 = some 12 := by decide +kernel
example : grammar.terminal 0 = some 0 := by decide +kernel
example : grammar.terminal 257 = some 2 := by decide +kernel
example : grammar.terminal 412 = some 173 := by decide +kernel
example : grammar.terminal 413 = none := by decide +kernel
example : grammar.terminal 1 = none := by decide +kernel
example : grammar.rule 634 = some ⟨373, [331], none⟩ := by decide +kernel
example : grammar.rule 635 = none := by decide +kernel

example : grammar.conflict 448 14 = .shift := by decide +kernel
example : grammar.conflict 450 12 = .reduce := by decide +kernel
example : grammar.conflict 448 12 = .reduce := by decide +kernel
example : grammar.conflict 451 167 = .shift := by decide +kernel
example : grammar.conflict 460 131 = .reject := by decide +kernel
example : grammar.conflict 456 14 = .reduce := by decide +kernel
example : grammar.conflict 456 167 = .shift := by decide +kernel
example : grammar.conflict 162 12 = .unresolved := by decide +kernel

private theorem unary (n lhs : Nat) {s : Nat} {t : Tree} {input : List Terminal}
    (child : Derives grammar s t input) (rule : grammar.rule n = some ⟨lhs, [s], none⟩) :
    Derives grammar lhs (.node n [t]) input := by
  have h := Derives.node rule (.cons child .nil)
  simpa only [List.append_nil] using h

private def echo : Tree :=
  .node 162 [.leaf ⟨52, 0, 3⟩,
    .node 397 [.node 398 [.node 487 [.node 535 [.leaf ⟨21, 3, 4⟩]]]], .leaf ⟨176, 4, 6⟩]

private def listTree : Tree := .node 85 [.node 86 [], .node 111 [echo]]

theorem echo_file :
    Derives grammar 185 (.node 0 [.node 1 [listTree], .leaf ⟨0, 6, 6⟩])
      [⟨52, 0, 3⟩, ⟨21, 3, 4⟩, ⟨176, 4, 6⟩, ⟨0, 6, 6⟩] := by
  have digit := Derives.leaf (g := grammar) ⟨21, 3, 4⟩ (by decide)
  have value := unary 487 331 (unary 535 349 digit rfl) rfl
  have exprs := unary 397 322 (unary 398 323 value rfl) rfl
  have start := Derives.leaf (g := grammar) ⟨52, 0, 3⟩ (by decide)
  have stop := Derives.leaf (g := grammar) ⟨176, 4, 6⟩ (by decide)
  have stmt : Derives grammar 218 echo [⟨52, 0, 3⟩, ⟨21, 3, 4⟩, ⟨176, 4, 6⟩] :=
    .node (p := ⟨218, [52, 322, 176], none⟩) rfl (.cons start (.cons exprs (.cons stop .nil)))
  have empty : Derives grammar 191 (.node 86 []) [] :=
    .node (p := ⟨191, [], none⟩) rfl .nil
  have statements : Derives grammar 191 listTree [⟨52, 0, 3⟩, ⟨21, 3, 4⟩, ⟨176, 4, 6⟩] :=
    .node (p := ⟨191, [191, 202], none⟩) rfl
      (.cons empty (.cons (unary 111 202 stmt rfl) .nil))
  have eof := Derives.leaf (g := grammar) ⟨0, 6, 6⟩ (by decide)
  exact .node (p := ⟨185, [186, 0], none⟩) rfl
    (.cons (unary 1 186 statements rfl) (.cons eof .nil))

theorem echo_trace :
    decode grammar [.reduce 86, .shift ⟨52, 0, 3⟩, .shift ⟨21, 3, 4⟩,
      .reduce 535, .reduce 487, .reduce 398, .reduce 397, .shift ⟨176, 4, 6⟩,
      .reduce 162, .reduce 111, .reduce 85, .reduce 1, .shift ⟨0, 6, 6⟩, .reduce 0] =
      some (185, .node 0 [.node 1 [listTree], .leaf ⟨0, 6, 6⟩]) := by
  apply decode_iff.mpr
  exact ⟨echo_file, by simp [Tree.post, listTree, echo]⟩

example : (decode grammar [.reduce 86]).isSome := by decide +kernel
example : (decode grammar [.reduce 86, .reduce 86]).isNone := by decide +kernel
example : (decode grammar [.reduce 535]).isNone := by decide +kernel
example : (decode grammar [.reduce 635]).isNone := by decide +kernel
example : (decode grammar [.shift ⟨185, 0, 1⟩]).isNone := by decide +kernel
example : (decode grammar [.shift ⟨22, 3, 4⟩, .reduce 535]).isNone := by decide +kernel
example : (decode grammar [.shift ⟨0, 6, 6⟩, .reduce 86, .reduce 1, .reduce 0]).isNone := by decide +kernel

end Spec.PHP.Full
