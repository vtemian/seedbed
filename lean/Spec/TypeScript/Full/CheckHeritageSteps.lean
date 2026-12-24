import Spec.TypeScript.Full.CheckHeritagePrior
import Spec.TypeScript.Full.CheckOperandRun

namespace Spec.TypeScript.Full.Heritage

abbrev Answer := Option (Alternative .heritage_check × Span)

inductive Stage where
  | repeatExtends | lateExtends | interfaceImplements | repeatImplements | oneBase | common

def stage (owner : Kind) (extendsWord : Bool) (seen : Prior) : Stage :=
  if extendsWord then
    if seen.repeated then .repeatExtends
    else if owner.classLike then
      if seen.any then .lateExtends else .oneBase
    else .common
  else if owner == .interfaceDeclaration then .interfaceImplements
  else if seen.repeated then .repeatImplements else .common

def common (xs : Initial.Items Node) : Answer := do
  if xs.trailingComma then
    return (⟨"trailing_comma", by decide⟩, ⟨xs.span.stop - 1, xs.span.stop⟩)
  guard xs.values.isEmpty
  return (⟨"empty", by decide⟩, ⟨xs.span.start, xs.span.start⟩)

def finish (env : CheckEnv) (start : Nat) (xs : Initial.Items Node) (which : Stage) : Answer :=
  let span := Span.mk start xs.span.start
  match which with
  | .repeatExtends => some (⟨"repeat_extends", by decide⟩, span)
  | .lateExtends => some (⟨"late_extends", by decide⟩, span)
  | .repeatImplements => some (⟨"repeat_implements", by decide⟩, span)
  | .interfaceImplements => some (⟨"interface_implements", by decide⟩, span)
  | .oneBase =>
    match xs.values[1]? with
    | none => common xs
    | some base => (OperandCheck.tokenAt env base.span.start).map
      (fun t => (⟨"multiple_bases", by decide⟩, t))
  | .common => common xs

theorem clause (env : CheckEnv) (path : List Ancestor) (s : Span) (flags : Flags) (k : TokenKind)
    (hk : k ∈ [TokenKind.kwExtends, .kwImplements]) (xs : Initial.Items Node) :
    heritageClauseIssue env ⟨.mk s .heritageClause (.token k hk (.many xs .nil)) flags, path⟩ =
      path.head?.bind fun a => finish env s.start xs (stage a.parent.kind (k == .kwExtends)
        (prior s.start (k == .kwExtends) empty (a.parent.childrenAt "heritageClauses"))) := by
  cases path with
  | nil => rfl
  | cons a rest =>
    let before := (a.parent.childrenAt "heritageClauses").takeWhile (·.span.start < s.start)
    let repeated := before.any (fun n => clauseKeyword n == some k)
    let key := Span.mk s.start xs.span.start
    change (show Answer from do
      if k == TokenKind.kwExtends then
        if repeated then return (⟨"repeat_extends", by decide⟩, key)
        if a.parent.kind.classLike then
          if !before.isEmpty then return (⟨"late_extends", by decide⟩, key)
          if let some second := xs.values[1]? then
            let .ok t := Initial.scan env.src second.span.start .normal env.kind.mode | none
            return (⟨"multiple_bases", by decide⟩, t.span)
      else
        if a.parent.kind == Kind.interfaceDeclaration then
          return (⟨"interface_implements", by decide⟩, key)
        if repeated then return (⟨"repeat_implements", by decide⟩, key)
      common xs) = _
    simp only [prior_eq _ _ hk, List.head?_cons, Option.bind_some, stage, repeated, before]
    generalize (a.parent.childrenAt "heritageClauses").takeWhile (·.span.start < s.start) = prior
    cases k == .kwExtends with
    | false =>
      cases a.parent.kind == .interfaceDeclaration <;>
        cases prior.any (fun n => clauseKeyword n == some k) <;> rfl
    | true =>
      cases prior.any (fun n => clauseKeyword n == some k) <;>
        cases a.parent.kind.classLike <;> cases prior.isEmpty <;> try rfl
      simp only [finish, OperandCheck.tokenAt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases xs.values[1]? with
      | none => rfl
      | some second =>
        change (show Answer from do
          let .ok t := Initial.scan env.src second.span.start .normal env.kind.mode | none
          return (⟨"multiple_bases", by decide⟩, t.span)) =
            (OperandCheck.tokenAt env second.span.start).map
              (fun t => (⟨"multiple_bases", by decide⟩, t))
        unfold OperandCheck.tokenAt
        cases Initial.scan env.src second.span.start .normal env.kind.mode <;> rfl

def policy (owner : Kind) (extendsWord : Bool) : Option Bool :=
  if !extendsWord && owner.classLike then some true
  else if extendsWord && owner == .interfaceDeclaration then some false else none

def report (env : CheckEnv) (e : Node) (implementation : Bool) : Answer := do
  guard (!e.entityNameExpression || e.flags.optionalChain)
  let span ← operandSpan env e
  if implementation then return (⟨"implements_name", by decide⟩, span)
  return (⟨"extends_name", by decide⟩, span)

def context : List Ancestor → Option Bool
  | a :: b :: _ => (keyword a.parent).bind (policy b.parent.kind)
  | _ => none

def element (env : CheckEnv) (v : Visit) (e : Node) : Answer := do
  if e.kind == .importKeyword && (v.node.itemsAt "typeArguments").isSome then
    return (⟨"invalid_import", by decide⟩, v.node.span)
  report env e (← context v.path)

private theorem keywords {a : Node} {k : TokenKind} (h : clauseKeyword a = some k) :
    k = .kwExtends ∨ k = .kwImplements := by
  obtain ⟨s, kind, fs, flags⟩ := a
  cases kind <;> try contradiction
  cases fs with
  | token t ht rest =>
    have eq : t = k := Option.some.inj h
    subst k
    simpa using ht

theorem classifier (env : CheckEnv) (v : Visit) :
    heritageIssue env v =
      if v.node.kind == .heritageClause then heritageClauseIssue env v
      else if v.node.kind == .expressionWithTypeArguments then
        (v.node.atRole "expression").bind (element env v)
      else none := by
  rw [heritageIssue]
  split
  · rfl
  cases v.node.kind == .expressionWithTypeArguments with
  | false => rfl
  | true =>
    cases v.node.atRole "expression" with
    | none => rfl
    | some e =>
      simp only [guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some, element]
      cases e.kind == .importKeyword && (v.node.itemsAt "typeArguments").isSome with
      | true => rfl
      | false =>
        cases v.path with
        | nil => rfl
        | cons a tail =>
          cases tail with
          | nil => rfl
          | cons b rest =>
            simp only [context, keyword]
            cases h : clauseKeyword a.parent with
            | none => rfl
            | some k =>
              rcases keywords h with rfl | rfl <;>
                simp only [policy, report, Option.map_some, Option.bind_some] <;>
                cases b.parent.kind.classLike <;> cases b.parent.kind == .interfaceDeclaration <;>
                cases !e.entityNameExpression || e.flags.optionalChain <;> try rfl
              all_goals cases operandSpan env e <;> rfl

end Spec.TypeScript.Full.Heritage
