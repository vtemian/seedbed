import Spec.TypeScript.Lexical.KeywordToken

namespace Spec.TypeScript.Initial

inductive NameRole where
  | ordinary | property | genericType
  deriving DecidableEq, Repr

def NameRole.label : NameRole → String
  | .ordinary => "ordinaryName"
  | .property => "propertyName"
  | .genericType => "genericTypeName"

def NameRole.acceptsWord (role : NameRole) (word : Word) : Bool :=
  match role with
  | .ordinary => word.category != .reserved
  | .property => true
  | .genericType =>
    match word.kind with
    | .kwFalse | .kwNull | .kwTrue | .kwThis | .kwVoid
    | .kwFunction | .kwImport | .kwNew | .kwTypeof
    | .kwInfer | .kwKeyof | .kwReadonly | .kwUnique
    | .kwAny | .kwBoolean | .kwNever | .kwNumber | .kwObject | .kwString
    | .kwSymbol | .kwUndefined | .kwUnknown | .kwBigint => false
    | _ => true

def NameRole.accepts (role : NameRole) (kind : TokenKind) : Bool :=
  kind == .identifier || kind.word.any role.acceptsWord

theorem NameRole.accepts_iff {role : NameRole} {kind : TokenKind} :
    role.accepts kind = true ↔ kind = .identifier ∨
      ∃ w ∈ wordTable, w.kind = kind ∧ role.acceptsWord w = true := by
  simp only [accepts, Bool.or_eq_true, beq_iff_eq, Option.any_eq_true,
    TokenKind.word_iff, and_assoc]

theorem NameRole.accepts_kind (role : NameRole) {w : Word} (h : w ∈ wordTable) :
    role.accepts w.kind = role.acceptsWord w := by
  have hw := Word.kind_word h
  have hn : w.kind ≠ .identifier := by
    intro he
    rw [he, show TokenKind.identifier.word = none by decide +kernel] at hw
    contradiction
  simp [accepts, hn, hw]

theorem NameRole.accepts_ne_eof {role : NameRole} {kind : TokenKind}
    (h : role.accepts kind = true) : kind ≠ .eof := by
  rcases accepts_iff.mp h with rfl | ⟨_, hw, rfl, _⟩
  · decide
  · exact Word.kind_ne_eof hw

example : (wordTable.filter NameRole.ordinary.acceptsWord).length = 48 := by decide +kernel
example : (wordTable.filter NameRole.genericType.acceptsWord).length = 61 := by decide +kernel

end Spec.TypeScript.Initial
