import Spec.TypeScript.JavaScript.FlowExamples

namespace Spec.TypeScript.JavaScript.DirectiveExamples

open FlowExamples

private def parameter (start stop : Nat) : ModuleExamples.Outcome :=
  .violation .directives "non_simple_parameter" ⟨start, stop⟩ 0

example : outcome "function f(a = 0) { 'use strict'; }" = parameter 11 16 := by decide +kernel
example : outcome "function f(a, ...xs){ 'other'; \"use strict\"; }" .mjs =
    parameter 14 19 := by decide +kernel
example : outcome "function* g({x}){ 'use strict' }" = parameter 12 15 := by decide +kernel
example : outcome "async ([x])=>{ 'use strict' }" .jsx = parameter 7 10 := by decide +kernel
example : outcome "(x=0)=>{ 'use strict'; throw\nx }" = parameter 1 4 := by decide +kernel
example : outcome "({m({x}){ 'use strict' }})" = parameter 4 7 := by decide +kernel
example : outcome "class C{set x([v]){'use strict'}}" = parameter 14 17 := by decide +kernel
example : outcome "function π(a=1,b=2){'use \\x73trict';'use strict'}" .cjs =
    parameter 12 15 := by decide +kernel

example : accepted "function f(a){'use strict'}" = true := by decide +kernel
example : accepted "function f(a=0){'use \\x73trict'}" = true := by decide +kernel
example : accepted "function f(...xs){'use \\\nstrict'}" = true := by decide +kernel
example : accepted "function f(...xs){;'use strict'}" = true := by decide +kernel
example : accepted "function f([x]){('use strict')}" = true := by decide +kernel
example : accepted "({m(x=1){'use strict' + x}})" = true := by decide +kernel
example : accepted "({x})=>'use strict'" .jsx = true := by decide +kernel
example : accepted "'use strict';function f(a=0){}" = true := by decide +kernel
example : accepted "class C{m(a=0){}}" .mjs = true := by decide +kernel

end Spec.TypeScript.JavaScript.DirectiveExamples
