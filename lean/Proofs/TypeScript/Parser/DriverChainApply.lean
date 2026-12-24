import Proofs.TypeScript.Parser.DriverMemberPath
import Spec.TypeScript.Full.ChainEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.chain

open Spec.TypeScript

def Built (src : Source) (s : full.Parser) (v : Full.Node) (stop : Nat)
    (r : core.result.Result full.Parsed error.ParseError) (t : full.Parser) : Prop :=
  full.Extends s t ∧ t.log = s.log ∧
    ((r = .Err .TooLarge ∧ U32.max < t.nodes.val.length) ∨
      ∃ item, r = .Ok item ∧ full.NodeRel src t item v stop)

def flags (ctx : Initial.Context) : Full.Flags :=
  { Full.Flags.ofContext ctx with optionalChain := true }

variable {src : Source} {s t : full.Parser} {left : full.Parsed} {node : Full.Node}
  {ctx : Initial.Context} {p stop : Nat} {item : full.Suffix} {a : Full.Suffix}
  {question : Option full.NodeId} {dot : Option Full.Node}

private theorem build_spec (h : s.log.Valid) (h32 : U32.max < Usize.max)
    (rel : full.NodeRel src s left node p) (x : full.SuffixRel src s item a)
    (lt : p < item.stop.val)
    (q : full.resolveOptional (full.decode src s.nodes.val) question = some dot) :
    build s (full.project ctx) left question item ⦃ r out =>
      Built src s (Full.Suffix.build (flags ctx) dot node a) item.stop.val r out ⦄ := by
  let n : full.Node :=
    ⟨⟨left.span.start, item.stop⟩, full.project ctx, .Optional left.id question item.action⟩
  have limits := rel.2.2.bounds
  rw [rel.2.1, specSpan] at limits
  change left.span.start.val ≤ left.span.stop.val ∧ left.span.stop.val ≤ src.length at limits
  rw [← rel.1] at limits
  have ok : n.span.start.val ≤ n.span.stop.val ∧ n.span.stop.val ≤ src.length :=
    ⟨limits.1.trans lt.le, x.bound⟩
  unfold build Built
  apply push_spec (n := n) h h32
  · have act := x.action
    have means := rel.2.2
    unfold full.AccessRel at act
    unfold full.Means at means
    rw [full.decodeNode, ite_eq_left ok]
    simp only [n, means, Option.bind, rel.2.1, specSpan, ↓reduceIte, q, act,
      Option.map_some, flags, ← x.stop]
    rfl
  · rw [Full.Suffix.build_span, rel.2.1, x.stop]
    rfl

private theorem dropped {α : Type} (xs : List α) (i : Nat) (x : α) :
    (xs.set i x).drop (i + 1) = xs.drop (i + 1) := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih => cases xs <;> simp [List.set, ih]

private theorem fold_spec {s : full.Parser} {left : full.Parsed} {node : Full.Node}
    {p : Nat} (rest : alloc.vec.Vec full.Suffix) (i : Usize)
    {xs : List full.Suffix} {vs : List Full.Suffix}
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (rel : full.NodeRel src s left node p)
    (eq : rest.val.drop i.val = xs) (parts : full.Parts src s p xs vs stop) :
    fold_loop s (full.project ctx) left rest i ⦃ r out =>
      Built src s (vs.foldl (Full.Suffix.build (flags ctx) none) node) stop r out ⦄ := by
  unfold fold_loop
  dsimp only
  split
  · have hi : i.val < rest.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons hi] at eq
    subst xs
    generalize same_vs : vs = values at parts ⊢
    cases parts with
    | cons rel' lt tail =>
      step as ⟨x, back, hx, hb⟩
      subst x
      apply WP.spec_bind (build_spec (ctx := ctx) (question := none) (dot := none)
        h h32 rel rel' lt rfl)
      rintro ⟨r, t⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨next, rfl, nextRel⟩)⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨grow, same, Or.inl ⟨rfl, size⟩⟩
      step as ⟨cf, hcf⟩
      subst cf
      step as ⟨j, hj⟩
      apply WP.spec_mono (fold_spec (back ⟨.NonNull, 0#usize⟩) j grow.2.1 h32 nextRel
        (by rw [hb, alloc.vec.Vec.set_val_eq, hj, dropped]) (tail.grow grow.2.2.1))
      rintro ⟨r, u⟩ ⟨ext, log, done⟩
      exact ⟨grow.trans ext, log.trans same, done⟩
  · rw [List.drop_eq_nil_of_le (by scalar_tac)] at eq
    subst xs
    cases parts
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl, Or.inr ⟨left, rfl, rel⟩⟩
termination_by vs.length
decreasing_by rw [same_vs]; exact Nat.lt_succ_self _

theorem apply_spec {parts : full.Chain} {c : Initial.Chain Full.Node}
    (h : s.log.Valid) (h32 : U32.max < Usize.max) (rel : full.NodeRel src s left node p)
    (hc : full.ChainRel src s parts c stop) (lt : p < c.first.stop) :
    «apply» s (full.project ctx) left parts ⦃ r out => Built src s (Full.applyChain ctx node c)
      stop r out ⦄ := by
  rw [hc.first.stop] at lt
  rw [hc.cursor]
  unfold «apply»
  apply WP.spec_bind (build_spec (ctx := ctx) (question := some parts.question)
    (dot := some c.questionDot) h h32 rel hc.first lt
    (Option.map_eq_some_iff.mpr ⟨_, hc.question, rfl⟩))
  rintro ⟨r, t⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨item, rfl, node'⟩)⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨grow, same, Or.inl ⟨rfl, size⟩⟩
  step as ⟨cf, hcf⟩
  subst cf
  apply WP.spec_mono (fold_spec (ctx := ctx) parts.rest 0#usize grow.2.1 h32 node'
    rfl (hc.rest.grow grow.2.2.1))
  rintro ⟨r, u⟩ ⟨ext, log, done⟩
  exact ⟨grow.trans ext, log.trans same, done⟩

end seedbed_typescript.parser.driver.chain
