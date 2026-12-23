import Spec.TypeScript.Full.EnumEval
import Spec.TypeScript.Full.ImportTokenRun
import Spec.TypeScript.Full.Incremental

namespace Spec.TypeScript.Full

open Initial

def enumMemberNode (ctx : Context) (key : Node) (value : Option Node) (stop : Nat) : Node :=
  Node.inContext ctx ⟨key.span.start, stop⟩ .enumMember (.child key (.optional value .nil))

def enumMemberValue (ctx : Context) (pos : Nat) (call : Call Value) (key : Node) : Reply Node :=
  bindReply (optReply pos (call .initializer (ctx.enter .allowIn) pos))
    fun init stop => .hit (enumMemberNode ctx key init stop) stop {}

def enumMemberReply (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  markReply .enum_member "named" pos
    (bindReply (call .property_name ctx pos) fun key q => enumMemberValue ctx q call key)

variable {src : Source} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_enumMember :
    eval src call ctx pos enumMember = enumMemberReply ctx pos call := by
  rw [enumMember, eval_tag, ite_eq_left (by rfl)]
  simp only [eval_importMap, eval_seq, eval_ref, eval_opt, eval_within, eval_here,
    bindReply_assoc, bindReply_pure, enumMemberReply, enumMemberValue, enumMemberNode]

theorem run_incremental_enum_member (d : Nat) (on : extra .enum_member = true) :
    run (incremental extra) src (d + 1) .enum_member ctx pos =
      enumMemberReply ctx pos (run (incremental extra) src d) := by
  rw [run, incremental_step (body := enumMember) on rfl]
  exact eval_enumMember

end Spec.TypeScript.Full
