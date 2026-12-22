import Spec.TypeScript.Regex.SetOperand

namespace Spec.TypeScript.Regex

private def separator (v : View) (op pos : Nat) : Read Unit :=
  let c := v.code pos
  if c != 38 && c != 45 then ⟨(), pos, [.missing pos]⟩
  else if v.code (pos + 1) != c then
    ⟨(), pos + 1, [⟨if c == 38 then .unexpected else .mixedOperators, pos, pos + 1⟩]⟩
  else
    let bad := if c != op then [Issue.mk .mixedOperators pos (pos + 2)] else []
    if c == 38 && v.code (pos + 2) == 38 then
      ⟨(), pos + 3, bad ++ [⟨.unexpected, pos + 2, pos + 3⟩]⟩
    else ⟨(), pos + 2, bad⟩

private def chain (ctx : Context) (nested : Nat → Read Bool) (op pos : Nat)
    (strings : Bool) : Read Bool :=
  if _h : pos < ctx.input.size then
    if ctx.input.code pos == 93 then ⟨strings, pos, []⟩
    else
      let sep := separator ctx.input op pos
      if classEnd ctx.input sep.next then
        ⟨strings, sep.next, sep.issues ++ [⟨.setOperand, sep.next, sep.next⟩]⟩
      else
        let r := setOperand ctx nested sep.next
        let tail := chain ctx nested op (max (pos + 1) r.next) (strings && r.value.strings)
        {tail with issues := sep.issues ++ r.issues ++ tail.issues}
  else ⟨strings, pos, []⟩
termination_by ctx.input.size - pos
decreasing_by exact Nat.sub_lt_sub_left _h (Nat.le_max_left _ _)

private def unionStep (ctx : Context) (nested : Nat → Read Bool) (invert : Bool)
    (start : Nat) (left : Read Operand) : Read Bool :=
  let v := ctx.input
  let pos := left.next
  if setOperator v pos then ⟨false, pos + 2, [⟨.mixedOperators, pos, pos + 2⟩]⟩
  else if v.code pos == 38 then ⟨false, pos + 1, [⟨.unexpected, pos, pos + 1⟩]⟩
  else if v.code pos != 45 then ⟨false, pos, []⟩
  else if classEnd v (pos + 1) then ⟨false, pos + 1, []⟩
  else setRange ctx nested invert start left

private def unionTail (ctx : Context) (nested : Nat → Read Bool) (invert : Bool)
    (start : Nat) (left : Read Operand) (strings : Bool) : Read Bool :=
  if _h : start < ctx.input.size then
    let r := unionStep ctx nested invert start left
    let pos := max (start + 1) r.next
    let possible := strings || r.value
    if classEnd ctx.input pos then ⟨possible, pos, r.issues⟩
    else
      let item := if setOperator ctx.input pos then
          Read.mk (Operand.mk (some beyond) false) (pos + 2) [⟨.mixedOperators, pos, pos + 2⟩]
        else setOperand ctx nested pos
      let tail := unionTail ctx nested invert pos item possible
      {tail with issues := r.issues ++ item.issues ++ tail.issues}
  else ⟨strings, start, []⟩
termination_by ctx.input.size - start
decreasing_by exact Nat.sub_lt_sub_left _h (Nat.le_max_left _ _)

private def setBody (ctx : Context) (nested : Nat → Read Bool) (start : Nat)
    (invert : Bool) : Read Bool :=
  let v := ctx.input
  if classEnd v start then ⟨false, start, []⟩
  else
    let first := if setOperator v start then
        Read.mk (Operand.mk none false) start [⟨.setOperand, start, start⟩]
      else setOperand ctx nested start
    let pos := first.next
    let c := v.code pos
    if setOperator v pos then
      let tail := chain ctx nested c pos first.value.strings
      let sub := c == 45
      let possible := if sub then first.value.strings else tail.value
      let problem := if invert && possible then
          [Issue.mk .stringComplement start (if sub then pos else tail.next)]
        else []
      let errors := if sub then problem ++ tail.issues else tail.issues ++ problem
      ⟨!invert && possible, tail.next, first.issues ++ errors⟩
    else
      let ordinary := c != 45 && c != 38
      let left := if ordinary then complementIssue invert start first else []
      let tail := unionTail ctx nested invert start first (ordinary && first.value.strings)
      ⟨!invert && tail.value, tail.next, first.issues ++ left ++ tail.issues⟩

def classSet (ctx : Context) (pos : Nat) : Read Bool :=
  if _h : pos < ctx.input.size then
    let invert := ctx.input.code (pos + 1) == 94
    let start := if invert then pos + 2 else pos + 1
    let nested := fun next => classSet ctx (max (pos + 1) next)
    let result := setBody ctx nested start invert
    let close := ctx.input.expectCode 93 result.next
    ⟨result.value, close.next, result.issues ++ close.issues⟩
  else ⟨false, pos, [.missing pos]⟩
termination_by ctx.input.size - pos
decreasing_by exact Nat.sub_lt_sub_left _h (Nat.le_max_left _ _)

private def sample (s : String) : Read Bool := classSet (.ascii s .sets) 0

example : sample "[]" = ⟨false, 2, []⟩ := by decide +kernel
example : sample "[^]" = ⟨false, 3, []⟩ := by decide +kernel
example : sample "[[a-z]\x2D\x2D[aeiou]]" = ⟨false, 16, []⟩ := by decide +kernel
example : sample "[a&&[b\x2D\x2Dc]]" = ⟨false, 11, []⟩ := by decide +kernel
example : sample "[a&&b\x2D\x2Dc]" =
    ⟨false, 9, [⟨.mixedOperators, 5, 7⟩]⟩ := by decide +kernel
example : sample "[a&&]" = ⟨false, 5, [⟨.setOperand, 4, 4⟩]⟩ := by decide +kernel
example : sample "[z-a]" = ⟨false, 5, [⟨.reversedRange, 1, 4⟩]⟩ := by decide +kernel
example : sample "[\\q{ab}&&a]" = ⟨false, 11, []⟩ := by decide +kernel
example : sample "[\\q{ab}\x2D\x2Da]" = ⟨true, 11, []⟩ := by decide +kernel
example : sample "[^\\q{ab}]" = ⟨false, 9, [⟨.stringComplement, 2, 8⟩]⟩ := by decide +kernel
example : sample "[[]" = ⟨false, 3, [.missing 3]⟩ := by decide +kernel

end Spec.TypeScript.Regex
