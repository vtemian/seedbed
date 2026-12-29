import Spec.PHP.Initial

namespace Spec.PHP.Initial

private def ascii (s : String) : Source := s.toList.map Char.toNat

example : opening (ascii "<?pHp") = some (.php, 5) := by decide
example : opening (ascii "<?PHP\r\n ") = some (.php, 7) := by decide
example : opening (ascii "<?php\t ") = some (.php, 6) := by decide
example : opening (ascii "<?phpx") = none := by decide
example : opening [60, 63, 112, 104, 112, 0] = none := by decide
example : htmlWidth (ascii "foo<?phpx<?=1") = 9 := by decide
example : htmlWidth [0, 255, 60, 63, 61] = 2 := by decide
example : closing (ascii "?>\n\r") = some 3 := by decide
example : closing (ascii "?> ") = some 2 := by decide

theorem mixed_tokens :
    scan (ascii "A<?php echo 1 + 2 * 3; ?>B") 0 false = some
      [⟨.html, 0, 1⟩, ⟨.openTag, 1, 7⟩, ⟨.echo, 7, 11⟩, ⟨.whitespace, 11, 12⟩,
       ⟨.integer, 12, 13⟩, ⟨.whitespace, 13, 14⟩, ⟨.plus, 14, 15⟩, ⟨.whitespace, 15, 16⟩,
       ⟨.integer, 16, 17⟩, ⟨.whitespace, 17, 18⟩, ⟨.star, 18, 19⟩, ⟨.whitespace, 19, 20⟩,
       ⟨.integer, 20, 21⟩, ⟨.semicolon, 21, 22⟩, ⟨.whitespace, 22, 23⟩,
       ⟨.closeTag, 23, 25⟩, ⟨.html, 25, 26⟩, ⟨.eof, 26, 26⟩] := by decide +kernel

theorem mixed_file : derives (ascii "A<?php echo 1 + 2 * 3; ?>B")
    [.html 0 1, .echo 7 11 (.add (.term (.number 12)) 14 (.times (.number 16) 18 20)) 21 22,
     .empty 23 25, .html 25 26] := by
  unfold derives
  rw [mixed_tokens]
  decide

theorem echo_tag : derives (ascii "A<?=1+2*3?>\r\nB")
    [.html 0 1, .echo 1 4 (.add (.term (.number 4)) 5 (.times (.number 6) 7 8)) 9 13,
     .html 13 14] := by
  unfold derives
  decide +kernel

example : derives (ascii "<?=1+2+3;")
    [.echo 0 3 (.add (.add (.term (.number 3)) 4 (.number 5)) 6 (.number 7)) 8 9] := by
  unfold derives
  decide +kernel

example : scan (ascii "<?php echo1;") 0 false = none := by decide +kernel
example : scan (ascii "<?=1**2?>") 0 false = none := by decide +kernel

theorem empty_echo (tree : List Statement) : ¬ derives (ascii "<?=?>") tree := by
  have raw : scan (ascii "<?=?>") 0 false =
      some [⟨.echoTag, 0, 3⟩, ⟨.closeTag, 3, 5⟩, ⟨.eof, 5, 5⟩] := by decide +kernel
  intro h
  unfold derives at h
  rw [raw] at h
  have same : [Token.mk .echo 0 3, ⟨.semicolon, 3, 5⟩] = tree.flatMap Statement.tokens :=
    List.append_cancel_right (bs := [Token.mk .eof 5 5]) (Option.some.inj h)
  cases tree with
  | nil => contradiction
  | cons stmt tail =>
    cases stmt with
    | html | empty => simp [Statement.tokens] at same
    | echo i j expr a b =>
      have ne : expr.tokens ≠ [] := by
        cases expr with
        | term value => cases value <;> simp [Expression.tokens, Product.tokens]
        | add => simp [Expression.tokens]
      cases ht : expr.tokens with
      | nil => exact ne ht
      | cons => simp [Statement.tokens, ht] at same

end Spec.PHP.Initial
