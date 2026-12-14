import Proofs.Parser.PrimaryCallDef
import Proofs.Parser.CmpPairs
import Proofs.Parser.ListSpec
open Aeneas Aeneas.Std Result
open seedbed_python seedbed_python.parser

namespace seedbed_python.parser

theorem stub_noMatch (src : List Nat) (toks : List Spec.Tok) (r : Spec.Rule) (p : Nat)
    (hr : r.isStub = true) : SpecAns Spec.noMatchStubs src toks r p .noMatch := by
  have hw : r.written = none := Option.isNone_iff_eq_none.mp hr
  refine ⟨1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by scalar_tac⟩
  simp only [Spec.parseRule]
  rw [Spec.run_succ]
  simp [Spec.grammar, Spec.spine, hw, hr, Spec.noMatchStubs, Spec.noMatchBodies, Spec.Peg.never,
    Spec.exec, Spec.execChoice, Spec.ruleRes, Spec.Res.outcome]

theorem stub_rule_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8) (r : Spec.Rule)
    (hr : r.isStub = true) (f : RuleFn) (hf : ∀ a s p b, f a s p b = ok (.Ok none, s)) (b : Usize) :
    RuleSpec Spec.noMatchStubs toks src r f b := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [hf]
  simp only [Aeneas.Std.WP.spec_ok, Aeneas.Std.WP.uncurry']
  exact ⟨hg, Grow.refl _, trivial, trivial, hm, stub_noMatch _ _ _ _ hr, hms⟩

theorem stub_stmt_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8) (r : Spec.Rule)
    (hr : r.isStub = true) (f : RuleFn) (hf : ∀ a s p b, f a s p b = ok (.Ok none, s)) (b : Usize) :
    StmtSpec Spec.noMatchStubs toks src r f b := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [hf]
  simp only [Aeneas.Std.WP.spec_ok, Aeneas.Std.WP.uncurry']
  exact ⟨hg, Grow.refl _, trivial, trivial, hm, stub_noMatch _ _ _ _ hr, hms⟩

theorem stub_list_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8) (r : Spec.Rule)
    (hr : r.isStub = true) (f : ListFn) (hf : ∀ a s p b, f a s p b = ok (.Ok none, s)) (b : Usize) :
    ListSpec Spec.noMatchStubs toks src r f b := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [hf]
  simp only [Aeneas.Std.WP.spec_ok, Aeneas.Std.WP.uncurry']
  exact ⟨hg, Grow.refl _, trivial, trivial, hm, stub_noMatch _ _ _ _ hr, hms⟩

theorem stub_pair_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8) (r : Spec.Rule)
    (hr : r.isStub = true) (f : PairFn) (hf : ∀ a s p b, f a s p b = ok (.Ok none, s)) (b : Usize) :
    PairSpec Spec.noMatchStubs toks src r f b := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [hf]
  simp only [Aeneas.Std.WP.spec_ok, Aeneas.Std.WP.uncurry']
  exact ⟨hg, Grow.refl _, trivial, trivial, hm, stub_noMatch _ _ _ _ hr, hms⟩

theorem stub_args_spec (toks : alloc.vec.Vec token.Token) (src : Slice U8) (r : Spec.Rule)
    (hr : r.isStub = true) (f : ArgsFn) (hf : ∀ a s p b, f a s p b = ok (.Ok none, s)) (b : Usize) :
    ArgsSpec Spec.noMatchStubs toks src r f b := by
  intro seeds s pos he hfit hg hp hml hm hms
  rw [hf]
  simp only [Aeneas.Std.WP.spec_ok, Aeneas.Std.WP.uncurry']
  exact ⟨hg, Grow.refl _, trivial, trivial, hm, stub_noMatch _ _ _ _ hr, hms⟩

end seedbed_python.parser
