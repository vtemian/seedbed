import Proofs.TypeScript.Parser.DriverNodeRun
import Proofs.TypeScript.Parser.DriverChoice
import Spec.TypeScript.Full.DeclarationShapes
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.declaration

open Spec.TypeScript

def Part.spec : Part → Full.DeclarationPart
  | .Function => .fnDecl
  | .Class => .classDecl
  | .Alias => .alias
  | .Interface => .interfaceDecl
  | .Enum => .enumDecl
  | .Module => .moduleDecl
  | .Equals => .equals
  | .Import => .imports
  | .Default => .defaultValue
  | .Assignment => .assignment
  | .NamespaceExport => .namespaceExport
  | .Export => .exports
  | .Variable => .variableDecl

def Part.rule : Part → rule.NodeRule
  | .Function => .FunctionDeclaration
  | .Class => .ClassDeclaration
  | .Alias => .TypeAliasDeclaration
  | .Interface => .InterfaceDeclaration
  | .Enum => .EnumDeclaration
  | .Module => .ModuleDeclaration
  | .Equals => .ImportEqualsDeclaration
  | .Import => .ImportDeclaration
  | .Default => .ExportDefault
  | .Assignment => .ExportAssignment
  | .NamespaceExport => .NamespaceExportDeclaration
  | .Export => .ExportDeclaration
  | .Variable => .VariableStatement

def Style.spec (x : Style) : Full.DeclarationStyle :=
  ⟨x.exported, x.is_async, x.ambient⟩

def common : List Part :=
  [.Alias, .Interface, .Enum, .Module, .Equals, .Import, .Default, .Assignment,
    .NamespaceExport, .Export, .Variable]

def route (k : TokenKind) : Part × List Part :=
  if k = .kwFunction then (.Function, common)
  else if k = .kwClass then (.Class, common)
  else (.Alias, common.tail)

def Linked : List Part → Prop
  | [] => True
  | p :: ps => next p = ok ps.head? ∧ Linked ps

theorem route_linked (k : TokenKind) : Linked ((route k).1 :: (route k).2) := by
  unfold route
  split
  · exact ⟨rfl, by repeat' constructor⟩
  split <;> repeat' constructor

theorem route_eq (k : TokenKind) :
    Full.DeclarationPart.route k = ((route k).1 :: (route k).2).map Part.spec := by
  unfold Full.DeclarationPart.route route
  split <;> first | rfl | split <;> rfl

theorem first_eq (k : token.TokenKind) : first k = ok (route (specTokenKind k)).1 := by
  simp only [first, kind_eq, Std.bind_ok, decide_eq_true_eq, route,
    show specTokenKind .KwFunction = .kwFunction by rfl,
    show specTokenKind .KwClass = .kwClass by rfl]
  split <;> first | rfl | split <;> rfl

theorem target_eq (p : Part) : target p = ok p.rule := by cases p <;> rfl

theorem scope_eq (ctx : Initial.Context) (style : Style) (p : Part) :
    scope (full.project ctx) style p = ok (full.project (p.spec.scope style.spec ctx)) := by
  cases p <;> rfl

theorem child_eq (src : Full.Read.Input) (d : Nat) (p : Part) (ctx : Initial.Context) (pos : Nat) :
    nodeRun src d p.rule ctx pos = p.spec.read
      (Full.Read.run (Full.incremental Full.driverRules) src d) ctx pos := by
  cases p <;> rfl

theorem resume_keep (s : full.Parser) (head : Head) (part : Part) (r : Reply)
    (ne : r ≠ .Err (.Parse .Miss)) : resume s head part r = finish s head r := by
  cases r with
  | Ok => simp only [resume, Std.bind_ok]; rfl
  | Err err =>
    cases err with
    | Pending => simp only [resume, Std.bind_ok]; erw [Std.bind_ok]; rfl
    | Parse e =>
      cases e <;> first | contradiction | (simp only [resume, Std.bind_ok]; erw [Std.bind_ok]; rfl)

end seedbed_typescript.parser.driver.declaration
