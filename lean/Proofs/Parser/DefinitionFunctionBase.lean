import Proofs.Parser.DefinitionClassRest
import Proofs.Parser.DefinitionFunctionFinish
import Proofs.Parser.DefinitionComment
import Proofs.Parser.Repeat
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def fnNode (isA : Bool) (nm : Spec.Span) (av : Spec.Node) (ds bs : List Spec.Node) (rv : Option Spec.Node)
    (tv : List Spec.Node) (sp : Spec.Span) : Spec.Node :=
  if isA then .asyncFunctionDef nm av bs ds rv tv sp else .functionDef nm av bs ds rv tv sp

def decF (ds : List Spec.Node) : Spec.Node → Spec.Node
  | .functionDef a b c _ d e f => .functionDef a b c ds d e f
  | .asyncFunctionDef a b c _ d e f => .asyncFunctionDef a b c ds d e f
  | n => n

theorem decF_fnNode (isA : Bool) (nm : Spec.Span) (av : Spec.Node) (ds bs : List Spec.Node)
    (rv : Option Spec.Node) (tv : List Spec.Node) (sp : Spec.Span) :
    decF ds (fnNode isA nm av [] bs rv tv sp) = fnNode isA nm av ds bs rv tv sp := by
  cases isA <;> rfl

def FunQ (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (pos k : Nat) (ds : List Spec.Node)
    (nodes : View) (t : Spec.PTree Spec.Value) (hit : Hit tree.NodeId) : Prop :=
  ∃ n, (Spec.grammar st).action src toks .function_def_raw pos hit.«end».val (.alt k t) = .node n ∧
    Means nodes hit.value (decF ds n)

def fnTailItems : List (Spec.Peg Spec.Rule) :=
  [.opt (.seq [.tok .Rarrow, .ref .expression]), .tok .Colon, .opt (.ref .func_type_comment), .ref .block]

def fnParamItems : List (Spec.Peg Spec.Rule) :=
  .tok .Lpar :: .opt (.ref .params) :: .tok .Rpar :: fnTailItems

def fnRest : List (Spec.Peg Spec.Rule) := .opt (.ref .type_params) :: fnParamItems

def fnAlt0 : Spec.Peg Spec.Rule := .seq (.tok .KwDef :: .tok .Name :: fnRest)

def fnAlt1 : Spec.Peg Spec.Rule := .seq (.tok .KwAsync :: .tok .KwDef :: .tok .Name :: fnRest)

theorem fn_body (st : Spec.Stubs) : (Spec.grammar st).body .function_def_raw =
    .choice ([fnAlt0] ++ [fnAlt1]) := rfl

theorem fn_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .function_def_raw = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem fn_action_node (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q k : Nat)
    (t : Spec.PTree Spec.Value) (n : Spec.Node)
    (h : (Spec.grammar st).action src toks .function_def_raw p q (.alt k t) = .node n) :
    decF [] n = n ∧ ∀ ds, Spec.withDecorators ds n = .node (decF ds n) := by
  have h' : Spec.functionDefRawAction toks (Spec.extra toks p q) (.alt k t) = .node n := by
    simpa [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction] using h
  unfold Spec.functionDefRawAction at h'
  split at h' <;> (try split at h') <;>
    first
    | (injection h' with h'; subst h'; exact ⟨rfl, fun ds => rfl⟩)
    | cases h'

def FnAct (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (pos k : Nat) (isA : Bool)
    (nm : Spec.Span) (tv : List Spec.Node) (av : Spec.Node) (acc : List (Spec.PTree Spec.Value)) : Prop :=
  ∀ q c rt ft bs rv, Spec.returnsOf rt = some rv →
    (Spec.grammar st).action src toks .function_def_raw pos q
      (.alt k (.seq (acc ++ [rt, .tok c, ft, .val (.nodes bs)]))) =
      .node (fnNode isA nm av [] bs rv tv (Spec.extra toks pos q))

theorem fn_act_sync (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (pos i : Nat)
    (tv : List Spec.Node) (optT : Spec.PTree Spec.Value) (lp rp : Nat) (ps : Spec.PTree Spec.Value)
    (av : Spec.Node) (hT : Spec.orelseOf optT = some tv) (hP : Spec.paramsOf toks lp ps = some av) :
    FnAct st src toks pos 0 false (Spec.tokSpan toks i) tv av
      [.tok pos, .tok i, optT, .tok lp, ps, .tok rp] := by
  intro q c rt ft bs rv hr
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.functionDefRawAction, hT, hP, hr, fnNode]

theorem fn_act_async (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (pos d i : Nat)
    (tv : List Spec.Node) (optT : Spec.PTree Spec.Value) (lp rp : Nat) (ps : Spec.PTree Spec.Value)
    (av : Spec.Node) (hT : Spec.orelseOf optT = some tv) (hP : Spec.paramsOf toks lp ps = some av) :
    FnAct st src toks pos 1 true (Spec.tokSpan toks i) tv av
      [.tok pos, .tok d, .tok i, optT, .tok lp, ps, .tok rp] := by
  intro q c rt ft bs rv hr
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.functionDefRawAction, hT, hP, hr, fnNode]

theorem olr_err (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8) (N : Spec.Rule)
    (q f f' : Nat) (hf : f ≤ f') (nodes : View) (rest : List (Spec.Peg Spec.Rule))
    (acc : List (Spec.PTree Spec.Value)) {Q : Spec.PTree Spec.Value → Hit tree.NodeId → Prop}
    (e : error.ParseError)
    (a : Agrees st (specSrc src) (specToks toks) N q f' nodes (.Err e)) :
    Agree (fun n => SQ st (specSrc src) (specToks toks) n (.opt (.ref N) :: rest) acc q) f Q nodes.Big
      (.Err e) := by
  cases e with
  | InvalidSyntax o => exact optref_error_ev st _ _ N rest acc q (ev_run a)
  | TooDeep o =>
    exact optref_none st _ _ N rest acc q f (run_none_of_parseRule (parseRule_none_le st _ _ hf a))
  | TooLarge => exact a

end seedbed_python.parser
