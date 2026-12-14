import Proofs.Parser.KvBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

instance : Hitty tree.Operator where
  bound _ _ _ _ := True
  shift := fun _ _ => trivial
  mean t v _ := v = Spec.Value.op t
  grow := fun h _ => h

abbrev AugassignSpec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) : Prop :=
  SpecG st toks src .augassign statement.parse_augassign b

end seedbed_python.parser
