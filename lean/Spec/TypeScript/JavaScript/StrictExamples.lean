import Spec.TypeScript.JavaScript.FlowExamples

namespace Spec.TypeScript.JavaScript.StrictExamples

open FlowExamples

private def restricted (start stop : Nat) : ModuleExamples.Outcome :=
  .violation .strict_names "restricted" ⟨start, stop⟩ 4

private def withStatement (start : Nat) : ModuleExamples.Outcome :=
  .violation .strict_names "with_statement" ⟨start, start + 4⟩ 5

private def deleted (start stop : Nat) : ModuleExamples.Outcome :=
  .violation .strict_names "delete_identifier" ⟨start, stop⟩ 6

example : outcome "var eval;" .mjs = restricted 4 8 := by decide +kernel
example : outcome "var {x:arguments}=o" .js .module = restricted 7 16 := by decide +kernel
example : outcome "'use strict';var ev\\u0061l" .cjs = restricted 17 26 := by decide +kernel
example : outcome "function f(arguments){}" .jsx .module = restricted 11 20 := by decide +kernel
example : outcome "'use strict';eval++" = restricted 13 17 := by decide +kernel
example : outcome "arguments+=1" .mjs = restricted 0 9 := by decide +kernel
example : outcome "π;with(x){}" .jsx .module = withStatement 3 := by decide +kernel
example : outcome "class C{m(){with(x){}}}" = withStatement 12 := by decide +kernel
example : outcome "with(x){};break;" .mjs = withStatement 0 := by decide +kernel
example : outcome "delete x" .js .module = deleted 7 8 := by decide +kernel
example : outcome "function f(){'use strict';delete x}" = deleted 33 34 := by decide +kernel
example : outcome "'use strict';delete π" .jsx = deleted 20 22 := by decide +kernel
example : outcome "with(x){}}" .mjs = .error (.syntaxError 9) := by decide +kernel

example : outcome "with(x){}" .cjs .module = .ok 9 := by decide +kernel
example : accepted "var eval;arguments++;delete x" = true := by decide +kernel
example : accepted "'use \\x73trict';with(x){}" .jsx = true := by decide +kernel
example : accepted "{'use strict';delete x}" = true := by decide +kernel
example : accepted "const {eval:x}=o;o.arguments=x" .mjs = true := by decide +kernel
example : accepted "delete 0;delete o.x;delete o[x]" .mjs = true := by decide +kernel
example : accepted "'use strict';L:var x;" = true := by decide +kernel
example : accepted "<A eval={o.arguments}/>" .jsx = true := by decide +kernel

example : outcome "delete (((x)))" .mjs = deleted 10 11 := by decide +kernel
example : outcome "'use strict';delete ((π))" = deleted 22 24 := by decide +kernel
example : outcome "<A>{delete (x)}</A>" .jsx .module = deleted 12 13 := by decide +kernel
example : outcome "class C{#x;m(){delete this.#x}}" =
    .violation .operator_check "delete_private" ⟨22, 29⟩ 35 := by decide +kernel
example : outcome "class C{#x;m(){delete ((this.#x))}}" .jsx =
    .violation .operator_check "delete_private" ⟨24, 31⟩ 35 := by decide +kernel
example : outcome "class C{#x;m(o){delete (o.#x)}}" =
    .violation .operator_check "delete_private" ⟨24, 28⟩ 35 := by decide +kernel

example : accepted "delete (((x)))" .cjs = true := by decide +kernel
example : accepted "delete ((x,y))" .mjs = true := by decide +kernel
example : accepted "delete (x?.a);delete (x).a" .mjs = true := by decide +kernel
example : accepted "class C{#x;m(){delete this.#x.a}}" = true := by decide +kernel

end Spec.TypeScript.JavaScript.StrictExamples
