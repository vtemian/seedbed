import Proofs.Parser.ParamOptKwds
import Proofs.Parser.ParamSlashWDFam
import Proofs.Parser.ParamKwds
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem def_optional_kwds_eq (src : Slice U8) (s : Parser) (p y : Usize) :
    parameter.optional_kwds src s p y = optKwdsBody parameter.parse_kwds src s p y := rfl

theorem def_maybe_loop_eq (src : Slice U8) (s : Parser) (y : Usize) (q : parameter.PairSequence) :
    parameter.repeat_param_maybe_default_loop src s y q =
      wdLoopBody defPairKit parameter.parse_param_maybe_default
        parameter.repeat_param_maybe_default_loop src s y q := by
  rw [parameter.repeat_param_maybe_default_loop]
  rfl

theorem def_optional_kwds_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (y : Usize) (f : Nat) (hf : f ≤ y.val / 2) (he : EndsEof toks) (p : Usize)
    (hp : p.val < toks.val.length) (hfit : SeedsFit .kwds seeds p.val)
    (hK : RuleSpec st toks src .kwds parameter.parse_kwds y) (s : Parser)
    (hg : Good toks s) (hml : s.memo.val.length = toks.val.length)
    (hm : MemoCorrect st (specSrc src) (specToks toks) seeds (viewOf s) s.memo.val)
    (hms : MemoSolid toks s.memo.val) :
    parameter.optional_kwds src s p y ⦃ r s' => Good toks s' ∧ Grow s s' ∧
      OptKwdsPostK .kwds st toks src seeds p f s' r ⦄ :=
  optional_kwds_specK .kwds parameter.parse_kwds parameter.optional_kwds def_optional_kwds_eq st toks src
    seeds y f hf he p hp hfit hK s hg hml hm hms

end seedbed_python.parser
