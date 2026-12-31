import Spec.TypeScript.JavaScript.Checks
import Spec.TypeScript.JavaScript.ModuleExamples

namespace Spec.TypeScript.JavaScript.FlowExamples

def outcome (text : String) (kind : FileKind := .js) (base : SourceType := .script) :
    ModuleExamples.Outcome :=
  ModuleExamples.shape (read (Spec.Lexical.utf8_text text) kind base 128)

def accepted (text : String) (kind : FileKind := .js) : Bool :=
  match outcome text kind with
  | .ok _ => true
  | _ => false

example : outcome "break;" = .violation .control_flow "unbound_break" ⟨0, 6⟩ 8 := by decide +kernel
example : outcome "continue;" .mjs =
    .violation .control_flow "unbound_continue" ⟨0, 9⟩ 9 := by decide +kernel
example : outcome "while(x){function f(){break;}}" =
    .violation .control_flow "cross_function" ⟨22, 28⟩ 10 := by decide +kernel
example : outcome "π:{π:;}" = .violation .labels "duplicate" ⟨4, 6⟩ 11 := by decide +kernel
example : outcome "x:{\\u0078:;}" .jsx =
    .violation .labels "duplicate" ⟨3, 9⟩ 11 := by decide +kernel
example : outcome "a:{class C{static{a:{a:;}}}}" .mjs =
    .violation .labels "duplicate" ⟨21, 22⟩ 11 := by decide +kernel
example : outcome "break done;" = .violation .labels "break_target" ⟨0, 11⟩ 12 := by decide +kernel
example : outcome "a:{continue a;}" .jsx =
    .violation .labels "continue_target" ⟨3, 14⟩ 13 := by decide +kernel
example : outcome "switch(x){default:default /*x*/ : y;}" =
    .violation .switch "duplicate_default" ⟨18, 33⟩ 14 := by decide +kernel
example : outcome "π;throw/*\n*/x" .jsx =
    .violation .throw "line_break" ⟨8, 8⟩ 15 := by decide +kernel
example : outcome "return x;" .cjs .module =
    .violation .control_flow "return_outside" ⟨0, 6⟩ 16 := by decide +kernel
example : outcome "class C{static{return;}}" =
    .violation .control_flow "static_return" ⟨15, 21⟩ 17 := by decide +kernel

example : accepted "a:b:while(x){continue a;break b;}" = true := by decide +kernel
example : accepted "a:{class C{static{a:;}}}" = true := by decide +kernel
example : accepted "a:{function f(){a:;}}" .jsx = true := by decide +kernel
example : accepted "a:;a:;" .cjs = true := by decide +kernel
example : accepted "while(x){continue;break;}" .mjs = true := by decide +kernel
example : accepted "switch(x){default:break;case 0:}" = true := by decide +kernel
example : accepted "throw <A/>" .jsx = true := by decide +kernel
example : accepted "class C{static{()=>{return;}}}" = true := by decide +kernel
example : accepted "class C{set x(v){return v;}}" = true := by decide +kernel

theorem import_type : outcome "import type X from 'm'" .js .module =
    .violation .import_clause "type" ⟨0, 22⟩ 352 := by decide +kernel
example : outcome "import type X from 'm';break;" .mjs =
    .violation .import_clause "type" ⟨0, 23⟩ 352 := by decide +kernel
example : outcome "break;import type X from 'm'" .mjs =
    .violation .control_flow "unbound_break" ⟨0, 6⟩ 8 := by decide +kernel
example : outcome "return;}" = .error (.syntaxError 7) := by decide +kernel

end Spec.TypeScript.JavaScript.FlowExamples
