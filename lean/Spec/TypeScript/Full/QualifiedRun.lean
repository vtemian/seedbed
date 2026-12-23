import Spec.TypeScript.Full.EntityNameEval
import Spec.TypeScript.Full.NamedEval

namespace Spec.TypeScript.Full

open Initial

def checkedPropertyReply (ctx : Context) (pos : Nat) (kind : TokenKind) (answer : Reply Node) :
    Reply Node :=
  match cutReply pos answer with
  | .fail reason => .fail reason
  | .hit name stop tr =>
    if !ctx.flags.typeProbe && kind == .privateIdentifier then .fail (.syntaxError name.span.stop)
    else .hit name stop tr

def qualifiedPropertyReply (ctx : Context) (pos : Nat) (t : Token) (answer : Reply Node) :
    Reply Node :=
  if propertyWord t then checkedPropertyReply ctx pos t.kind answer
  else if ctx.flags.typeProbe then
    .hit (Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)) pos {}
  else if t.kind = .eof then checkedPropertyReply ctx pos t.kind answer
  else .fail (.syntaxError t.span.start)

def qualifiedNameReply (src : Source) (ctx : Context) (pos d : Nat) : Reply Node :=
  match scan src pos .normal ctx.mode with
  | .error e => .fail (.lexical e)
  | .ok dot =>
    if dot.kind = .dot then
      match scan src dot.span.stop .normal ctx.mode with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .less then .fail .miss
        else dotFinish .qualified_name pos dot (qualifiedPropertyReply ctx dot.span.stop t
          (run grammar src d .property_access ctx dot.span.stop))
    else .fail .miss

variable {src : Source} {ctx : Context} {pos d : Nat} {t : Token}

private theorem checkedProperty_committed (k : TokenKind) (answer : Reply Node) :
    checkedPropertyReply ctx pos k answer ≠ .fail .miss := by
  cases answer with
  | fail reason => cases reason <;> simp [checkedPropertyReply, cutReply]
  | hit name stop tr =>
    simp only [checkedPropertyReply, cutReply]
    split <;> simp

theorem qualifiedProperty_committed (t : Token) (answer : Reply Node) :
    qualifiedPropertyReply ctx pos t answer ≠ .fail .miss := by
  unfold qualifiedPropertyReply
  split
  · exact checkedProperty_committed _ _
  split
  · simp
  split
  · exact checkedProperty_committed _ _
  · simp

private theorem propertyAccess_private {name : Node} {stop : Nat} {tr : Derivation}
    (hs : scan src pos .normal ctx.mode = .ok t)
    (hit : run grammar src d .property_access ctx pos = .hit name stop tr) :
    (name.kind == .privateIdentifier) = (t.kind == .privateIdentifier) := by
  have hp : propertyHit ctx pos t = .hit name stop tr := by
    cases d with
    | zero => cases hit
    | succ d =>
      rw [run_property_access, propertyAccessReply, hs] at hit
      simp only [propertyLook] at hit
      grind
  rw [propertyHit] at hp
  split at hp
  next hk => cases hp; rw [hk]; rfl
  next hk =>
    cases hp
    apply Bool.eq_iff_iff.mpr
    simp [hk, Node.inContext, Node.kind]

private theorem checkedProperty_validation (d : Nat)
    (hs : scan src pos .normal ctx.mode = .ok t) :
    (match cutReply pos (run grammar src d .property_access ctx pos) with
     | .fail reason => Reply.fail reason
     | .hit name stop tr =>
       match (if !ctx.flags.typeProbe && name.kind == .privateIdentifier
         then some name.span.stop else none) with
       | none => .hit name stop tr
       | some p => .fail (.syntaxError p)) =
      checkedPropertyReply ctx pos t.kind (run grammar src d .property_access ctx pos) := by
  cases hit : run grammar src d .property_access ctx pos with
  | fail reason => cases reason <;> rfl
  | hit name stop tr =>
    simp only [checkedPropertyReply, cutReply, propertyAccess_private hs hit]
    cases (!ctx.flags.typeProbe && t.kind == .privateIdentifier) <;> rfl

private theorem eval_qualifiedRight (d : Nat) (hs : scan src pos .normal ctx.mode = .ok t) :
    eval (owner := .qualified_name) src (run grammar src d) ctx pos
      (.validate (fun ctx (name : Node) =>
        if !ctx.flags.typeProbe && name.kind == .privateIdentifier then some name.span.stop else none)
        (.choice missingQualifiedName (requiredProperty (.ref .property_access)))) =
      qualifiedPropertyReply ctx pos t (run grammar src d .property_access ctx pos) := by
  rw [eval, eval_choice, missingQualifiedName_result hs, eval_requiredProperty, eval_ref,
    requiredPropertyReply, hs, qualifiedPropertyReply]
  have valid := checkedProperty_validation d hs
  cases hc : cutReply pos (run grammar src d .property_access ctx pos) <;>
    rw [hc] at valid <;> cases hw : propertyWord t <;>
    cases hp : ctx.flags.typeProbe <;> by_cases he : t.kind = .eof <;>
    simp [choiceReply, hw, hp, he] at valid ⊢ <;> exact valid

theorem run_qualified_name (d : Nat) :
    run grammar src (d + 1) .qualified_name ctx pos = qualifiedNameReply src ctx pos d := by
  change eval src (run grammar src d) ctx pos qualifiedName = _
  rw [qualifiedName, eval_tag, ite_eq_left (by rfl), eval, eval, tok, eval, qualifiedNameReply]
  cases scan src pos .normal ctx.mode with
  | error => rfl
  | ok dot =>
    by_cases hd : dot.kind = .dot
    · have hdot : dot.kind = .dot ∧ dot.kind ≠ .eof := ⟨hd, by rw [hd]; decide⟩
      simp only [ite_eq_left hdot, ite_eq_left hd]
      rw [eval, eval, eval]
      cases ht : scan src dot.span.stop .normal ctx.mode with
      | error => rfl
      | ok next =>
        by_cases hk : next.kind = .less
        · simp [hk, markReply]
        · have guardOk : (next.kind != .less) = true := by simpa using hk
          simp only [ite_eq_left guardOk, ite_eq_right hk, eval_qualifiedRight d ht]
          cases qualifiedPropertyReply ctx dot.span.stop next
            (run grammar src d .property_access ctx dot.span.stop) <;> rfl
    · simp [hd, markReply]

end Spec.TypeScript.Full
