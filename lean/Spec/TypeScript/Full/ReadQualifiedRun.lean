import Spec.TypeScript.Full.ReadNamedEval
import Spec.TypeScript.Full.QualifiedRun

namespace Spec.TypeScript.Full.Read

open Initial

def qualifiedNameReply (src : Input) (ctx : Context) (pos d : Nat) : Reply Node :=
  match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | .error e => .fail (.lexical e)
  | .ok dot =>
    if dot.kind = .dot then
      match Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes dot.span.stop .normal with
      | .error e => .fail (.lexical e)
      | .ok t =>
        if t.kind = .less then .fail .miss
        else dotFinish .qualified_name pos dot (qualifiedPropertyReply ctx dot.span.stop t
          (Read.run grammar src d .property_access ctx dot.span.stop))
    else .fail .miss

variable {src : Input} {ctx : Context} {pos d : Nat} {t : Token}

private theorem missingQualifiedName_result {call : Call Value}
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval src.entry src.bytes call ctx pos missingQualifiedName =
      if ctx.flags.typeProbe && !propertyWord t then
        .hit (Node.inContext ctx ⟨pos, pos⟩ .identifier (.derived .nil)) pos {}
      else .fail .miss := by
  cases hp : ctx.flags.typeProbe <;> cases hw : propertyWord t <;>
    simp [missingQualifiedName, Doc.eval, hp, hs, hw, Derivation.append]

theorem propertyAccess_hit {name : Node} {stop : Nat} {tr : Derivation}
    (hs : Read.scan src pos .normal ctx.mode = .ok t)
    (hit : Read.run grammar src d .property_access ctx pos = .hit name stop tr) :
    propertyHit ctx pos t = .hit name stop tr := by
  unfold Read.scan at hs
  cases d with
  | zero => cases hit
  | succ d =>
    rw [run_property_access, propertyAccessReply, hs] at hit
    simp only [propertyLook] at hit
    grind

theorem propertyAccess_private {name : Node} {stop : Nat} {tr : Derivation}
    (hs : Read.scan src pos .normal ctx.mode = .ok t)
    (hit : Read.run grammar src d .property_access ctx pos = .hit name stop tr) :
    (name.kind == .privateIdentifier) = (t.kind == .privateIdentifier) := by
  have hp := propertyAccess_hit hs hit
  rw [propertyHit] at hp
  split at hp
  next hk => cases hp; rw [hk]; rfl
  next hk =>
    cases hp
    apply Bool.eq_iff_iff.mpr
    simp [hk, Node.inContext, Node.kind]

private theorem checkedProperty_validation (d : Nat)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    (match cutReply pos (Read.run grammar src d .property_access ctx pos) with
     | .fail reason => Reply.fail reason
     | .hit name stop tr =>
       match (if !ctx.flags.typeProbe && name.kind == .privateIdentifier
         then some name.span.stop else none) with
       | none => .hit name stop tr
       | some p => .fail (.syntaxError p)) =
      checkedPropertyReply ctx pos t.kind (Read.run grammar src d .property_access ctx pos) := by
  cases hit : Read.run grammar src d .property_access ctx pos with
  | fail reason => cases reason <;> rfl
  | hit name stop tr =>
    simp only [checkedPropertyReply, cutReply, propertyAccess_private (src := src) (ctx := ctx) hs hit]
    cases (!ctx.flags.typeProbe && t.kind == .privateIdentifier) <;> rfl

private theorem eval_qualifiedRight (d : Nat)
    (hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal = .ok t) :
    Doc.eval (owner := .qualified_name) src.entry src.bytes (Read.run grammar src d) ctx pos
      (.validate (fun ctx (name : Node) =>
        if !ctx.flags.typeProbe && name.kind == .privateIdentifier then some name.span.stop else none)
        (.choice missingQualifiedName (requiredProperty (.ref .property_access)))) =
      qualifiedPropertyReply ctx pos t (Read.run grammar src d .property_access ctx pos) := by
  rw [Doc.eval, Doc.eval_choice, missingQualifiedName_result (src := src) (ctx := ctx) hs,
    eval_requiredProperty (src := src), Doc.eval_ref,
    requiredPropertyReply, hs, qualifiedPropertyReply]
  have valid := checkedProperty_validation (src := src) (ctx := ctx) d hs
  cases hc : cutReply pos (Read.run grammar src d .property_access ctx pos) <;>
    rw [hc] at valid <;> cases hw : propertyWord t <;>
    cases hp : ctx.flags.typeProbe <;> by_cases he : t.kind = .eof <;>
    simp [choiceReply, hw, hp, he] at valid ⊢ <;> exact valid

theorem run_qualified_name (d : Nat) :
    Read.run grammar src (d + 1) .qualified_name ctx pos = qualifiedNameReply src ctx pos d := by
  change Doc.eval src.entry src.bytes (Read.run grammar src d) ctx pos qualifiedName = _
  rw [qualifiedName, Doc.eval_tag, ite_eq_left (by rfl), Doc.eval, Doc.eval, tok, Doc.eval, qualifiedNameReply]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok dot =>
    by_cases hd : dot.kind = .dot
    · have hdot : dot.kind = .dot ∧ dot.kind ≠ .eof := ⟨hd, by rw [hd]; decide⟩
      simp only [ite_eq_left hdot, ite_eq_left hd]
      rw [Doc.eval, Doc.eval, Doc.eval]
      cases ht : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes dot.span.stop .normal with
      | error => rfl
      | ok next =>
        by_cases hk : next.kind = .less
        · simp [hk, markReply]
        · have guardOk : (next.kind != .less) = true := by simpa using hk
          simp only [ite_eq_left guardOk, ite_eq_right hk, eval_qualifiedRight (src := src) (ctx := ctx) d ht]
          cases qualifiedPropertyReply ctx dot.span.stop next
            (Read.run grammar src d .property_access ctx dot.span.stop) <;> rfl
    · simp [hd, markReply]

end Spec.TypeScript.Full.Read
