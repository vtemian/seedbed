import Proofs.TypeScript.Parser.DriverFunctionReady
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.function_signature

open Spec.TypeScript

variable {src : Slice U8} {s t : full.Parser} {ctx scope : Initial.Context}
  {kind : Initial.FunctionKind} {tail : Tail} {build : Full.FunctionBuilder}
  {types : Option Full.Delimited} {ps : Full.Delimited} {first : Initial.Derivation}
  {pos : Usize} {ty : Option full.NodeId} {v : Option Full.Node}

theorem emit_spec (h : Ready src s t tail.head ctx scope kind pos first)
    (valid : tail.Valid (specSource src) t ctx build types ps)
    {body : Option full.NodeId} {block : Option Full.Node} {value : Full.Node}
    (ht : full.resolveOptional (full.decode (specSource src) t.nodes.val) ty = some v)
    (hb : full.resolveOptional (full.decode (specSource src) t.nodes.val) body = some block)
    (hi : pos.val ≤ (specSource src).length) (out : Output (build types ps v) block pos.val value) :
    emit t tail ty body pos ⦃ next u => delivers src s tail.head.key.q
      (.hit value pos.val first) next u ⦄ := by
  have own := valid.head.own
  have ts := valid.head.typesRel
  have params := valid.params.2
  generalize he : tail.head.key.owner = owner at own
  cases own with
  | @declaration star id n hn =>
    simp only [declared, Full.FunctionLead.build, Bool.false_eq_true, ↓reduceIte] at out
    cases out
    let fields : full.FunctionFields := ⟨star, id, tail.head.types, tail.parameters, ty⟩
    let node : full.Node := ⟨⟨tail.head.key.start, pos⟩, tail.head.key.q.context,
      .FunctionDeclaration fields body⟩
    have eq : emit t tail ty body pos = publish t node := by
      simp only [emit, he]
      rfl
    rw [eq]
    apply h.emit _ _ rfl
    · rw [full.decodeNode, ite_eq_left ⟨h.lo, hi⟩]
      simp only [node, fields, h.context, full.resolveFunctionDeclaration, hn, ts, params, ht, hb]
      rfl
    · rfl
  | classConstructor =>
    cases out
    let fields : full.ObjectBody := ⟨tail.head.types, tail.parameters, ty, body⟩
    let node : full.Node := ⟨⟨tail.head.key.start, pos⟩, tail.head.key.q.context, .Constructor fields⟩
    have eq : emit t tail ty body pos = publish t node := by
      simp only [emit, he]
      rfl
    rw [eq]
    apply h.emit _ _ rfl
    · rw [full.decodeNode, ite_eq_left ⟨h.lo, hi⟩]
      simp only [node, fields, h.context, full.resolveConstructor, ts, params, ht, hb]
      rfl
    · rfl
  | @accessor getter ms mods kw id key hm hk hs =>
    cases out
    unfold full.Means at hk
    let fields : full.ObjectBody := ⟨tail.head.types, tail.parameters, ty, body⟩
    let kind := if getter then full.Kind.ValueGetter ms id fields else full.Kind.ValueSetter ms id fields
    let node : full.Node := ⟨⟨tail.head.key.start, pos⟩, tail.head.key.q.context, kind⟩
    have eq : emit t tail ty body pos = publish t node := by
      simp only [emit, he]
      dsimp only [node, kind, fields]
      cases getter <;> simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    rw [eq]
    apply h.emit _ _ rfl
    · rw [full.decodeNode, ite_eq_left ⟨h.lo, hi⟩]
      cases getter <;>
        simp only [node, kind, fields, h.context, Bool.false_eq_true, ↓reduceIte,
          full.resolveValueAccessor, hm, hk, ts, params, ht, hb, Full.Node.valueAccessor, hs] <;> rfl
    · cases getter <;> simp only [Full.Node.valueAccessor, hs, Bool.false_eq_true, ↓reduceIte] <;> rfl
  | @method ms mods star id key question bang hm hk =>
    cases out
    unfold full.Means at hk
    let fields : full.ObjectBody := ⟨tail.head.types, tail.parameters, ty, body⟩
    let node : full.Node := ⟨⟨tail.head.key.start, pos⟩, tail.head.key.q.context,
      .MethodDeclaration ms star ⟨id, question, bang⟩ fields⟩
    have eq : emit t tail ty body pos = publish t node := by
      simp only [emit, he]
      rfl
    rw [eq]
    apply h.emit _ _ rfl
    · rw [full.decodeNode, ite_eq_left ⟨h.lo, hi⟩]
      simp only [node, fields, h.context, full.resolveObjectMethod, hm, hk, ts, params, ht, hb]
      rfl
    · rfl
  | @expression p modifier star id n hn =>
    simp only [expressed, Full.FunctionLead.build, ↓reduceIte] at out
    cases out with
    | expression _ block _ same =>
      cases body with
      | none => cases hb
      | some blockId =>
        obtain ⟨_, found, eq⟩ := Option.map_eq_some_iff.mp hb
        cases eq
        let fields : full.FunctionFields := ⟨star, id, tail.head.types, tail.parameters, ty⟩
        let node : full.Node := ⟨⟨tail.head.key.start, pos⟩, tail.head.key.q.context,
          .FunctionExpression p modifier fields blockId⟩
        have eq : emit t tail ty (some blockId) pos = publish t node := by
          simp only [emit, he]
          rfl
        rw [eq]
        apply h.emit _ _ rfl
        · rw [full.decodeNode, ite_eq_left ⟨h.lo, hi⟩]
          simp only [node, fields, h.context, full.resolveFunctionExpression, hn, ts, params,
            ht, found, same]
          rfl
        · change (⟨tail.head.key.start.val, block.span.stop⟩ : Span) = _
          rw [same]
          rfl

end seedbed_typescript.parser.driver.function_signature
