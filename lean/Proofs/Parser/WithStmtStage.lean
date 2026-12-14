import Proofs.Parser.WithStmtPlain
import Proofs.Parser.KvBase
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def wnode : compound.Flavor → List Spec.Node → List Spec.Node → Spec.Span → Spec.Node
  | .Plain, i, b, sp => .withStmt i b sp
  | .Async, i, b, sp => .asyncWithStmt i b sp

def parIdx : compound.Flavor → Nat
  | .Plain => 0
  | .Async => 2

def parTailL : compound.Flavor → List (Spec.Peg Spec.Rule)
  | .Plain => [.opt Spec.Peg.never, .ref .block]
  | .Async => [.ref .block]

def parTailA : compound.Flavor → List (Spec.PTree Spec.Value)
  | .Plain => [.opt none]
  | .Async => []

def plTailL : List (Spec.Peg Spec.Rule) := [.opt Spec.Peg.never, .ref .block]

def plTailA : List (Spec.PTree Spec.Value) := [.opt none]

def blkK (X acc : List (Spec.PTree Spec.Value)) : Spec.Res Spec.Value → Option (Spec.Res Spec.Value)
  | .ok t q => some (.ok (.seq (acc ++ X ++ [t])) q)
  | .fail => some .fail
  | .cutFail => some .fail
  | .error => some .error

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem SQ_optnever_cons (n : Nat) (rest : List (Spec.Peg Spec.Rule)) (acc : List (Spec.PTree Spec.Value))
    (q : Nat) :
    SQ st src toks n (.opt Spec.Peg.never :: rest) acc q = SQ st src toks n rest (acc ++ [.opt none]) q := by
  simp [SQ, Spec.execSeq, Spec.exec, Spec.Peg.never, Spec.optRes, Spec.execChoice, Spec.Peg.isCut]

theorem sq_tailB (n : Nat) (acc : List (Spec.PTree Spec.Value)) (e : Nat) :
    SQ st src toks n [.ref .block] acc e =
      (Spec.run (Spec.grammar st) src toks n [] e .block).bind (blkK [] acc) := by
  rw [SQ_ref]
  congr 1
  funext res
  cases res <;> simp [kont, blkK, SQ_nil]

theorem sq_tailN (n : Nat) (acc : List (Spec.PTree Spec.Value)) (e : Nat) :
    SQ st src toks n [.opt Spec.Peg.never, .ref .block] acc e =
      (Spec.run (Spec.grammar st) src toks n [] e .block).bind (blkK [.opt none] acc) := by
  rw [SQ_optnever_cons, sq_tailB]
  congr 1
  funext res
  cases res <;> simp [blkK, List.append_assoc]

theorem sq_parTail (fl : compound.Flavor) (n : Nat) (acc : List (Spec.PTree Spec.Value)) (e : Nat) :
    SQ st src toks n (parTailL fl) acc e =
      (Spec.run (Spec.grammar st) src toks n [] e .block).bind (blkK (parTailA fl) acc) := by
  cases fl
  · exact sq_tailN st src toks n acc e
  · exact sq_tailB st src toks n acc e

end

def StageOut (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (F : Nat → Option (Spec.Res Spec.Value)) (pre A X : List (Spec.PTree Spec.Value)) (e f : Nat)
    (nodes : View) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError → Prop
  | .Ok none => Eventually F .fail ∧ SpecAns st src toks .block e .noMatch
  | .Ok (some body) => ∃ bs, MeansAll nodes body.value.val bs ∧
      Eventually F (.ok (.seq (pre ++ A ++ X ++ [.val (.nodes bs)])) body.«end».val)
  | .Err (.InvalidSyntax _) => Eventually F .error
  | .Err (.TooDeep _) => F f = none
  | .Err .TooLarge => nodes.Big

theorem stage_block (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    (hd : List (Spec.Peg Spec.Rule) → List (Spec.Peg Spec.Rule)) (T : List (Spec.Peg Spec.Rule))
    (X : List (Spec.PTree Spec.Value))
    (hT : ∀ n acc e, SQ st src toks n T acc e =
      (Spec.run (Spec.grammar st) src toks n [] e .block).bind (blkK X acc))
    (pre A : List (Spec.PTree Spec.Value)) (q e f f' : Nat) (hff : f ≤ f')
    (hH : ∀ rest acc x, Eventually (fun n => SQ st src toks n rest (acc ++ A) e) x →
      Eventually (fun n => SQ st src toks n (hd rest) acc q) x)
    (hHn : ∀ rest acc, SQ st src toks f rest (acc ++ A) e = none →
      SQ st src toks f (hd rest) acc q = none)
    (nodes : View) (r2 : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError)
    (hA : AgreesL st src toks .block e f' nodes r2) :
    StageOut st src toks (fun n => SQ st src toks n (hd T) pre q) pre A X e f nodes r2 := by
  match r2, hA with
  | .Ok none, hA =>
    refine ⟨hH T pre _ ?_, hA⟩
    simp only [hT]
    exact eventually_bind (ev_run hA) (eventually_const (fun n => rfl))
  | .Ok (some body), ⟨bs, hsa, hmb⟩ =>
    refine ⟨bs, hmb, hH T pre _ ?_⟩
    simp only [hT]
    exact eventually_bind (ev_run hsa) (eventually_const (fun n => rfl))
  | .Err (.InvalidSyntax _), hA =>
    refine hH T pre _ ?_
    simp only [hT]
    exact eventually_bind (ev_run hA) (eventually_const (fun n => rfl))
  | .Err (.TooDeep _), hA =>
    refine hHn T pre ?_
    rw [hT, run_none_of_parseRule (parseRule_none_le st _ _ hff hA)]
    rfl
  | .Err .TooLarge, hA => exact hA

theorem tail_fail (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (T : List (Spec.Peg Spec.Rule))
    (X : List (Spec.PTree Spec.Value))
    (hT : ∀ n acc e, SQ st src toks n T acc e =
      (Spec.run (Spec.grammar st) src toks n [] e .block).bind (blkK X acc))
    (acc : List (Spec.PTree Spec.Value)) (e : Nat) (hs : SpecAns st src toks .block e .noMatch) :
    Eventually (fun n => SQ st src toks n T acc e) .fail := by
  simp only [hT]
  exact eventually_bind (ev_run hs) (eventually_const (fun n => rfl))

def wcOf (head : Hit (alloc.vec.Vec tree.NodeId)) :
    core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError →
    core.result.Result (Option (Hit compound.WithClauses)) error.ParseError
  | .Ok none => .Ok none
  | .Ok (some body) => .Ok (some ⟨⟨head.value, body.value⟩, body.«end»⟩)
  | .Err e => .Err e

theorem agreeG_of_stage (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)
    {F : Nat → Option (Spec.Res Spec.Value)} {pre A X : List (Spec.PTree Spec.Value)} {e f : Nat} {nodes : View}
    {Q : Spec.PTree Spec.Value → Hit compound.WithClauses → Prop}
    (head : Hit (alloc.vec.Vec tree.NodeId))
    (r2 : core.result.Result (Option (Hit (alloc.vec.Vec tree.NodeId))) error.ParseError)
    (hS : StageOut st src toks F pre A X e f nodes r2)
    (hq : ∀ bs (body : Hit (alloc.vec.Vec tree.NodeId)), MeansAll nodes body.value.val bs →
      Q (.seq (pre ++ A ++ X ++ [.val (.nodes bs)])) ⟨⟨head.value, body.value⟩, body.«end»⟩)
    (hne : r2 ≠ .Ok none) : AgreeG F f Q nodes.Big (wcOf head r2) := by
  match r2, hS with
  | .Ok none, _ => exact absurd rfl hne
  | .Ok (some body), ⟨bs, hmb, hev⟩ => exact ⟨_, hev, hq bs body hmb⟩
  | .Err (.InvalidSyntax _), hS => exact hS
  | .Err (.TooDeep _), hS => exact hS
  | .Err .TooLarge, hS => exact hS

def QW (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (fl : compound.Flavor) (nodes : View)
    (i : Nat) (t : Spec.PTree Spec.Value) (hit : Hit compound.WithClauses) : Prop :=
  ∃ is bs, MeansAll nodes hit.value.items.val is ∧ MeansAll nodes hit.value.body.val bs ∧
    ∀ p e, (Spec.grammar st).action src toks .with_stmt p e (.alt i t) =
      .node (wnode fl is bs (Spec.extra toks p e))

theorem with_par_action (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (fl : compound.Flavor)
    (c a1 a2 a3 : Nat) (o : Spec.PTree Spec.Value) (L : List (Spec.PTree Spec.Value)) (bs : List Spec.Node)
    (p e : Nat) :
    (Spec.grammar st).action src toks .with_stmt p e
      (.alt (parIdx fl) (.seq (forPre fl c ++ [.tok a1, .list L, o, .tok a2, .tok a3] ++ parTailA fl ++
        [.val (.nodes bs)]))) = .node (wnode fl (Spec.nodesOf L) bs (Spec.extra toks p e)) := by
  cases fl <;>
  simp [forPre, parIdx, parTailA, wnode, grammar_action, Spec.Rule.isStub, Spec.Rule.written,
    Spec.spineAction, Spec.withStmtAction]

theorem with_pl_action (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (fl : compound.Flavor)
    (c a3 : Nat) (L : List (Spec.PTree Spec.Value)) (bs : List Spec.Node) (p e : Nat) :
    (Spec.grammar st).action src toks .with_stmt p e
      (.alt (parIdx fl + 1) (.seq (forPre fl c ++ [.list L, .tok a3] ++ plTailA ++
        [.val (.nodes bs)]))) = .node (wnode fl (Spec.nodesOf L) bs (Spec.extra toks p e)) := by
  cases fl <;>
  simp [forPre, parIdx, plTailA, wnode, grammar_action, Spec.Rule.isStub, Spec.Rule.written,
    Spec.spineAction, Spec.withStmtAction]

end seedbed_python.parser
