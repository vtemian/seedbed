import Proofs.Parser.StarTwsaBase
import Proofs.Parser.PrimaryAlts
import Proofs.Parser.NameCtxProd
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def nameOrAttrBody : RuleFn :=
  orElse pattern.parse_attr (tokElse .Name (nameCtxProd .Load) noMatchFn)

theorem parse_attr_eq : pattern.parse_attr = parseLR .Attr := by
  funext src s pos x
  unfold pattern.parse_attr parseLR
  rfl

theorem attr_raw_eq : pattern.attr_raw = refThen pattern.parse_name_or_attr attrTail := by
  funext src s pos x
  unfold pattern.attr_raw refThen attrTail
  rfl

theorem parse_name_or_attr_eq : pattern.parse_name_or_attr = viaDescend nameOrAttrBody := by
  funext src s pos x
  unfold pattern.parse_name_or_attr viaDescend nameOrAttrBody orElse tokElse nameCtxProd noMatchFn
  rfl

theorem attr_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .Attr = pattern.attr_raw src s pos x := by
  unfold memo_dispatch
  rfl

def SeededSpec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (M : Memoized)
    (rule : Spec.Rule) (f : RuleFn) (x : Usize) : Prop :=
  ∀ (seeds : Seeds) (bs : Spec.Res Spec.Value) (s : Parser) (pos : Usize), EndsEof toks →
    (∀ t q, bs = .ok t q → pos.val < q) → Good toks s → pos.val < toks.val.length →
    s.memo.val.length = toks.val.length →
    MemoCorrect st (specSrc src) (specToks toks) (addSeed seeds M pos.val bs) (viewOf s) s.memo.val →
    MemoSolid toks s.memo.val →
    f src s pos x ⦃ r s' => Good toks s' ∧ Grow s s' ∧ HitOk toks pos s' r ∧ Solid toks r ∧
      IfOk r (MemoCorrect st (specSrc src) (specToks toks) (addSeed seeds M pos.val bs) (viewOf s')
        s'.memo.val ∧ MemoSolid toks s'.memo.val) ∧
      Agree (fun n => Spec.run (Spec.grammar st) (specSrc src) (specToks toks) n
        [(specRule M, pos.val, bs)] pos.val rule) (x.val / 2)
        (fun t hit => ∃ v, t = .val (.node v) ∧ Means (viewOf s') hit.value v)
        (viewOf s').Big r ⦄

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem noa_body : (Spec.grammar st).body .name_or_attr =
    .choice ([.seq [.ref .attr]] ++ [.seq [.tok .Name]]) := rfl

theorem attr_body : (Spec.grammar st).body .attr =
    .choice ([] ++ [.seq [.ref .name_or_attr, .tok .Dot, .tok .Name]]) := rfl

theorem noa_leftRec : (Spec.grammar st).leftRec .name_or_attr = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem noa_leader : (Spec.grammar st).leader .name_or_attr = some .attr := by
  simp [grammar_leader, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leader]

theorem attr_leftRec : (Spec.grammar st).leftRec .attr = true := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem attr_leader : (Spec.grammar st).leader .attr = some .attr := by
  simp [grammar_leader, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leader]

theorem action_noa_pass (p q : Nat) (v : Spec.Value) :
    (Spec.grammar st).action src toks .name_or_attr p q (.alt 0 (.seq [.val v])) = v := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.nameOrAttrAction,
    Spec.passOn]

theorem action_noa_name (p q i : Nat) :
    (Spec.grammar st).action src toks .name_or_attr p q (.alt 1 (.seq [.tok i])) =
      .node (.name .Load (Spec.tokSpan toks i)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.nameOrAttrAction]

theorem action_attr_rule (p q k i : Nat) (a : Spec.Node) :
    (Spec.grammar st).action src toks .attr p q (.alt 0 (.seq [.val (.node a), .tok k, .tok i])) =
      .node (.attribute a (Spec.tokSpan toks i) .Load (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.attrAction]

theorem noa_keep (p : Nat) (b : Spec.Res Spec.Value) :
    (Spec.grammar st).keep .name_or_attr [(.attr, p, b)] = [(.attr, p, b)] := by
  simp [Spec.Grammar.keep, noa_leader]

theorem noa_seeded_ok (n p q : Nat) (v : Spec.Node) :
    Spec.run (Spec.grammar st) src toks (n + 1) [(.attr, p, .ok (.val (.node v)) q)] p .name_or_attr =
      some (.ok (.val (.node v)) q) := by
  rw [Spec.run_succ, noa_leftRec, noa_keep]
  simp [noa_body, Spec.exec, Spec.execChoice, Spec.execSeq, Spec.seedFor, Spec.ruleRes,
    action_noa_pass]

theorem noa_seeded_name (n p : Nat) (hk : Spec.kindAt toks p = some .Name) :
    Spec.run (Spec.grammar st) src toks (n + 1) [(.attr, p, .fail)] p .name_or_attr =
      some (.ok (.val (.node (.name .Load (Spec.tokSpan toks p)))) (p + 1)) := by
  rw [Spec.run_succ, noa_leftRec, noa_keep]
  simp [noa_body, Spec.exec, Spec.execChoice, Spec.execSeq, Spec.seedFor, Spec.ruleRes,
    action_noa_name, hk]

theorem noa_seeded_none (n p : Nat) (hk : Spec.kindAt toks p ≠ some .Name) :
    Spec.run (Spec.grammar st) src toks (n + 1) [(.attr, p, .fail)] p .name_or_attr = some .fail := by
  rw [Spec.run_succ, noa_leftRec, noa_keep]
  simp [noa_body, Spec.exec, Spec.execChoice, Spec.execSeq, Spec.seedFor, Spec.ruleRes, hk]

theorem execSeq_toks {R V : Type} [DecidableEq R]
    (call1 call2 : Nat → R → Option (Spec.Res V)) (seeds1 seeds2 : Spec.Seeds R V)
    (ks : List token.TokenKind) (cut : Bool) (acc : List (Spec.PTree V)) (q : Nat) :
    Spec.execSeq src toks call1 seeds1 (ks.map Spec.Peg.tok) cut acc q =
      Spec.execSeq src toks call2 seeds2 (ks.map Spec.Peg.tok) cut acc q := by
  induction ks generalizing cut acc q with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : Spec.kindAt toks q = some k <;>
      simp [Spec.execSeq, Spec.exec, h, ih, Spec.Peg.isCut]

theorem bx_ref_seeded (R N : Spec.Rule) (p : Nat) (b : Spec.Res Spec.Value) (hRN : R ≠ N)
    (ks : List token.TokenKind) (n : Nat) :
    bx st src toks R p b n (.seq (.ref N :: ks.map Spec.Peg.tok)) =
      (Spec.run (Spec.grammar st) src toks n [(R, p, b)] p N).bind
        (kont st src toks n (ks.map Spec.Peg.tok) []) := by
  simp only [bx, Spec.exec, Spec.execSeq, Spec.seedFor, hRN, false_and, ite_false]
  congr 1
  funext res
  cases res with
  | ok t q =>
    simp only [kont, SQ, Spec.Peg.isCut, Bool.or_false]
    exact execSeq_toks src toks _ _ _ _ ks false _ q
  | fail => simp [kont]
  | cutFail => simp [kont]
  | error => simp [kont]

end

end seedbed_python.parser
