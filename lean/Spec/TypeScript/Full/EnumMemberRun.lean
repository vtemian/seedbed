import Spec.TypeScript.Full.ReadEntry
import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStructural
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

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos : Nat} {extra : Rule → Bool}

theorem eval_enumMember :
    Doc.eval src.entry src.bytes call ctx pos enumMember = enumMemberReply ctx pos call := by
  rw [enumMember, Doc.eval_tag, ite_eq_left (by rfl)]
  simp only [Doc.eval_importMap, Doc.eval_seq, Doc.eval_ref, Doc.eval_opt, Doc.eval_within, Doc.eval_here,
    bindReply_assoc, bindReply_pure, enumMemberReply, enumMemberValue, enumMemberNode]

theorem run_incremental_enum_member (d : Nat) (on : extra .enum_member = true) :
    Read.run (incremental extra) src (d + 1) .enum_member ctx pos =
      enumMemberReply ctx pos (Read.run (incremental extra) src d) := by
  rw [Read.incremental_step (body := enumMember) on rfl (by decide), Read.eval]
  exact eval_enumMember (src := src)

end Spec.TypeScript.Full
