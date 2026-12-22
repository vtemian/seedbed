import Spec.TypeScript.Full.CheckOrder
import Spec.TypeScript.Full.CheckWalk
import Spec.TypeScript.Full.Checks
import Spec.TypeScript.Full.SourceFile
import Spec.TypeScript.Regex.Validate

namespace Spec.TypeScript.Full

structure CheckEnv where
  src : Source
  kind : FileKind
  externalModule : Bool
  regexIssue : Option Regex.Located

def CheckEnv.atNode (env : CheckEnv) (n : Node) : List CheckEnv :=
  if n.kind == .regularExpressionLiteral then
    match Regex.diagnostics env.src n.span with
    | [] => [env]
    | issues => issues.map fun i => {env with regexIssue := some i}
  else [env]

structure SyntaxCheck where
  rule : Rule
  alternative : Alternative rule
  checkKind : Initial.resultKind rule = .check
  run : CheckEnv → Visit → Option Span

def Node.atRole (n : Node) (role : String) : Option Node :=
  (n.childRoles.find? fun p => p.1 == role).map Prod.snd

def Node.childrenAt (n : Node) (role : String) : List Node :=
  n.childRoles.filterMap fun p => if p.1 == role then some p.2 else none

def Fields.itemsAt {α : Type} (role : String) : {layout : List Slot} →
    Fields α layout → Option (Initial.Items α)
  | _, .nil => none
  | .many key :: _, .many xs rest => if key == role then some xs else rest.itemsAt role
  | .optionalMany key :: _, .optionalMany xs rest => if key == role then xs else rest.itemsAt role
  | _, .child _ rest | _, .optional _ rest | _, .token _ _ rest | _, .optionalToken _ _ rest
  | _, .flag _ rest | _, .derived rest => rest.itemsAt role

def Node.itemsAt (role : String) : Node → Option (Initial.Items Node)
  | .mk _ _ fs _ => fs.itemsAt role

def Node.hasRole (n : Node) (role : String) : Bool :=
  (n.atRole role).isSome

def SyntaxCheck.fromChoice {r : Rule} (choose : CheckEnv → Visit → Option (Alternative r × Span))
    (h : Initial.resultKind r = .check) (key : Alternative r) : SyntaxCheck :=
  ⟨r, key, h, fun env v => do
    let (found, span) ← choose env v
    guard (found == key)
    return span⟩

def Kind.callable : Kind → Bool
  | .functionDeclaration | .functionExpression | .arrowFunction | .«constructor»
  | .methodDeclaration | .getAccessor | .setAccessor => true
  | _ => false

def Kind.jumpBoundary (k : Kind) : Bool :=
  k.callable || k == .classStaticBlockDeclaration

def SyntaxCheck.localCheck {r : Rule} (h : Initial.resultKind r = .check) (c : NodeCheck r) :
    SyntaxCheck :=
  ⟨r, c.alternative, h, fun env v => c.run env.src env.kind.mode v.node⟩

def localChecks : List SyntaxCheck :=
  jsdocChecks.map (SyntaxCheck.localCheck (r := .jsdoc_type_check) rfl) ++
    enumMemberChecks.map (SyntaxCheck.localCheck (r := .enum_member_check) rfl)

def SyntaxCheck.issue (env : CheckEnv) (v : Visit) (c : SyntaxCheck × Nat) : Option SyntaxIssue :=
  (c.1.run env v).map fun s => ⟨c.1.rule, c.1.alternative, s, c.2⟩

def candidates (checks : List SyntaxCheck) (env : CheckEnv) (root : Node) : List SyntaxIssue :=
  let indexed := checks.zipIdx
  (root.visits []).flatMap fun v =>
    (env.atNode v.node).flatMap fun localEnv => indexed.filterMap (SyntaxCheck.issue localEnv v)

variable {src : Source} {kind : FileKind}

def SourceFile.env (file : SourceFile src kind) : CheckEnv :=
  ⟨src, kind, file.indicator.isSome, none⟩

def SourceFile.checkWith (file : SourceFile src kind) (checks : List SyntaxCheck) : Option SyntaxIssue :=
  firstIssue (candidates checks file.env file.tree)

theorem candidates_mem {checks : List SyntaxCheck} {env : CheckEnv} {root : Node} {i : SyntaxIssue} :
    i ∈ candidates checks env root ↔
      ∃ v ∈ root.visits [], ∃ e ∈ env.atNode v.node,
        ∃ p ∈ checks.zipIdx, SyntaxCheck.issue e v p = some i := by
  simp [candidates]

theorem candidates_reachable {checks : List SyntaxCheck} {env : CheckEnv} {root : Node} {i : SyntaxIssue}
    (h : i ∈ candidates checks env root) :
    ∃ v : Visit, v.node ∈ root.preorder ∧ ∃ e ∈ env.atNode v.node,
      ∃ p ∈ checks.zipIdx, SyntaxCheck.issue e v p = some i := by
  obtain ⟨v, hv, hp⟩ := candidates_mem.mp h
  refine ⟨v, ?_, hp⟩
  rw [← Node.visits_map [] root]
  exact List.mem_map.mpr ⟨v, hv, rfl⟩

theorem SourceFile.checkWith_minimum {file : SourceFile src kind} {checks : List SyntaxCheck}
    {i : SyntaxIssue} (hit : file.checkWith checks = some i) :
    (∃ v : Visit, v.node ∈ file.tree.preorder ∧
      ∃ e ∈ file.env.atNode v.node, ∃ p ∈ checks.zipIdx, SyntaxCheck.issue e v p = some i) ∧
    ∀ x ∈ candidates checks file.env file.tree, i.noLater x := by
  obtain ⟨hm, hl⟩ := firstIssue_some hit
  exact ⟨candidates_reachable hm, hl⟩

end Spec.TypeScript.Full
