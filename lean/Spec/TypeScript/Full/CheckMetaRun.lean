import Spec.TypeScript.Full.CheckMeta
import Spec.TypeScript.Full.CheckSuper

namespace Spec.TypeScript.Full.MetaCheck

def wrong := metaChecks[0]'(by decide)
def defer := metaChecks[1]'(by decide)
def context := metaChecks[2]'(by decide)

structure Result where
  badName : Option Span
  missingCall : Option Span
  badTarget : Option Span

def result (env : CheckEnv) (v : Visit) : Result :=
  ⟨wrong.run env v, defer.run env v, context.run env v⟩

def called (path : List Ancestor) : Bool :=
  path.head?.any fun a => a.parent.kind == .callExpression && a.role == "expression"

def permitted : Option Kind → Bool
  | some .«constructor» | some .functionDeclaration | some .functionExpression => true
  | _ => false

def empty : Result := ⟨none, none, none⟩

def evaluate (src : Source) (s : Span) (word : TokenKind) (key : Node) (path : List Ancestor) :
    Result :=
  if word == .kwNew then
    if key.identifierIs src "target" then
      if permitted (nearestContainer false 0 path) then empty else ⟨none, none, some s⟩
    else ⟨some key.span, none, none⟩
  else if key.identifierIs src "meta" || key.identifierIs src "defer" then
    if word == .kwImport && key.identifierIs src "defer" && !called path then
      ⟨none, some ⟨s.stop, s.stop⟩, none⟩
    else empty
  else ⟨some key.span, none, none⟩

theorem absent (env : CheckEnv) (n : Node) (path : List Ancestor)
    (off : n.kind ≠ .metaProperty) : result env ⟨n, path⟩ = empty := by
  obtain ⟨s, k, fs, flags⟩ := n
  change k ≠ .metaProperty at off
  cases k <;> first | contradiction | rfl

theorem present (env : CheckEnv) (s : Span) (kw : TokenKind) (key : Node) (flags : Flags)
    (ok : kw ∈ [TokenKind.kwNew, .kwImport]) (path : List Ancestor) :
    result env ⟨.mk s .metaProperty (.token kw ok (.child key .nil)) flags, path⟩ =
      evaluate env.src s kw key path := by
  have either : kw = .kwNew ∨ kw = .kwImport := by simpa using ok
  rcases either with rfl | rfl
  · change Result.mk
      (do guard (!key.identifierIs env.src "target"); return key.span)
      none
      (do
        guard (key.identifierIs env.src "target")
        match nearestContainer false 0 path with
        | some .«constructor» | some .functionDeclaration | some .functionExpression => none
        | _ => some s) = _
    unfold evaluate
    cases key.identifierIs env.src "target" with
    | false => rfl
    | true =>
      cases nearestContainer false 0 path with
      | none => rfl
      | some k => cases k <;> rfl
  · change Result.mk
      (do guard (!(key.identifierIs env.src "meta" || key.identifierIs env.src "defer"))
          return key.span)
      (do guard (key.identifierIs env.src "defer")
          guard (!called path)
          return ⟨s.stop, s.stop⟩)
      none = _
    unfold evaluate
    cases key.identifierIs env.src "meta" <;> cases key.identifierIs env.src "defer" <;>
      cases called path <;> rfl

end Spec.TypeScript.Full.MetaCheck
