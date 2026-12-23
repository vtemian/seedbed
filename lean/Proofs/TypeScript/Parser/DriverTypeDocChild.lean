import Proofs.TypeScript.Parser.DriverTypeDocOperand
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_doc

open Spec.TypeScript
open type_operator (Prefix child)

private theorem reference_eq (k : token.TokenKind) :
    reference k = ok (Full.bangReferenceName (specTokenKind k)) := by cases k <;> rfl

private theorem question_hole_eq (k : token.TokenKind) :
    question_hole k = ok (Full.docQuestionHole (specTokenKind k)) := by cases k <;> rfl

private theorem unknown_eq (k : token.TokenKind) :
    unknown k = ok (Full.unknownBoundary (specTokenKind k)) := by cases k <;> rfl

abbrev calls (src : Slice U8) (q : full.Request) :=
  Initial.run (Full.incremental Full.driverRules) (specSource src) q.depth.val

variable {src : Slice U8} {s t : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {x : token.Token}

private theorem bang_child_spec (a : Prefix src s t q ctx x) :
    (do let k ← bang_child src t.mode (header s q x false); ok (k, t)) ⦃ next u =>
      Delivers src (q.depth.val + 1) (answer src s q ctx x false
        (Full.docBangChild (specSource src) ctx x.span.stop.val (calls src q))) next u ⦄ := by
  have result : bang_child src t.mode (header s q x false) ⦃ k =>
      Delivers src (q.depth.val + 1) (answer src s q ctx x false
        (Full.docBangChild (specSource src) ctx x.span.stop.val (calls src q))) k t ⦄ := by
    unfold bang_child Full.docBangChild
    apply WP.spec_bind (scanner.scan_correct src x.span.stop .Normal t.mode)
    intro item hs
    simp only [specGoal, ← a.mode] at hs
    rw [← hs]
    cases item with
    | Err =>
      simp only [failed, WP.spec_ok]
      exact Delivers.done ⟨a.ext, rfl⟩
    | Ok first =>
      simp only [specScan, reference_eq, Std.bind_ok,
        show (specToken first).kind = specTokenKind first.kind by rfl]
      cases Full.bangReferenceName (specTokenKind first.kind)
      · simp only [Bool.false_eq_true, ↓reduceIte, request, WP.spec_ok]
        exact request_spec a false .PrimaryType rfl rfl
      · simp only [↓reduceIte, request, WP.spec_ok]
        exact reference_spec a
  apply WP.spec_bind result
  intro k done
  rw [WP.spec_ok]
  exact done

theorem bang_spec (a : Prefix src s t q ctx x) :
    bang src t (header s q x false) ⦃ next u =>
      Delivers src (q.depth.val + 1) (answer src s q ctx x false
        (Full.constituentReply (specSource src) ctx x.span.stop.val .intersection
          (Full.docBangChild (specSource src) ctx x.span.stop.val (calls src q)))) next u ⦄ := by
  have probe : (header s q x false).child.context.type_probe = ctx.flags.typeProbe := by
    simp only [header, child, a.context]
    rfl
  rw [bang, Full.constituentReply, probe]
  cases ctx.flags.typeProbe
  · exact bang_child_spec a
  simp only [↓reduceIte]
  apply WP.spec_bind (scanner.scan_correct src x.span.stop .TypeDelimiter t.mode)
  intro item hs
  simp only [specGoal, ← a.mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨a.ext, rfl⟩
  | Ok next =>
    have test := type_operator.boundary_eq next.kind .intersection
    change type_operator.boundary next.kind true =
      ok (Full.constituentBoundary .intersection (specTokenKind next.kind)) at test
    simp only [specScan, test, Std.bind_ok,
      show (specToken next).kind = specTokenKind next.kind by rfl]
    cases Full.constituentBoundary .intersection (specTokenKind next.kind)
    · exact bang_child_spec a
    · exact missing_spec a false

private theorem nullable_child_spec (a : Prefix src s t q ctx x) :
    nullable_child src t (header s q x true) ⦃ next u =>
      Delivers src (q.depth.val + 1) (answer src s q ctx x true
        (Full.docQuestionChild (specSource src) ctx x.span.stop.val (calls src q))) next u ⦄ := by
  have probe : (header s q x true).child.context.type_probe = ctx.flags.typeProbe := by
    simp only [header, child, a.context]
    rfl
  rw [nullable_child, Full.docQuestionChild, probe]
  cases ctx.flags.typeProbe
  · simp only [Bool.false_eq_true, ↓reduceIte, request, Std.bind_ok, WP.spec_ok]
    exact request_spec a true .«Type» rfl rfl
  simp only [↓reduceIte]
  apply WP.spec_bind (scanner.scan_correct src x.span.stop .Normal t.mode)
  intro item hs
  simp only [specGoal, ← a.mode] at hs
  rw [← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨a.ext, rfl⟩
  | Ok next =>
    simp only [specScan, question_hole_eq, Std.bind_ok,
      show (specToken next).kind = specTokenKind next.kind by rfl]
    cases Full.docQuestionHole (specTokenKind next.kind)
    · simp only [Bool.false_eq_true, ↓reduceIte, request, Std.bind_ok, WP.spec_ok]
      exact request_spec a true .«Type» rfl rfl
    · exact missing_spec a true

private theorem unknown_spec (a : Prefix src s t q ctx x) :
    publish t ⟨x.span, q.context, .JsDocUnknownType⟩ ⦃ next u =>
      Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s (.hit
        (Full.Node.inContext ctx (specSpan x.span) .jSDocUnknownType .nil) x.span.stop.val
        ⟨[specToken x], [⟨.jsdoc_question_type, "unknown", q.pos.val, x.span.stop.val⟩]⟩)) next u ⦄ := by
  let node : full.Node := ⟨x.span, q.context, .JsDocUnknownType⟩
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val) node =
      some (Full.Node.inContext ctx (specSpan x.span) .jSDocUnknownType .nil) := by
    rw [full.decodeNode, ite_eq_left a.bounds]
    simp only [node, a.context]
    rfl
  apply WP.spec_mono (publish_spec (s := t) a.ext.2.1 a.wide hd rfl)
  rintro ⟨next, u⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
  · exact Delivers.done ⟨a.ext.trans grow, Or.inl size⟩
  apply Delivers.done
  refine ⟨a.ext.trans grow, _, _, _, rfl, Or.inl ⟨p, rfl, built⟩, ?_⟩
  simp [same, a.tokens]

theorem question_spec (a : Prefix src s t q ctx x) :
    question src t (header s q x true) ⦃ next u =>
      Delivers src (q.depth.val + 1) (cursorPost src q.pos.val s
        (Full.docQuestionAfter (specSource src) ctx q.pos.val (specToken x) (calls src q)))
      next u ⦄ := by
  rw [question, Full.docQuestionAfter]
  apply WP.spec_bind (scanner.scan_correct src x.span.stop .TypeDelimiter t.mode)
  intro item hs
  simp only [specGoal, ← a.mode] at hs
  simp only [show (specToken x).span.stop = x.span.stop.val by rfl, ← hs]
  cases item with
  | Err =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact Delivers.done ⟨a.ext, rfl⟩
  | Ok next =>
    simp only [specScan, unknown_eq, Std.bind_ok,
      show (specToken next).kind = specTokenKind next.kind by rfl]
    cases Full.unknownBoundary (specTokenKind next.kind)
    · exact nullable_child_spec a
    · exact unknown_spec a

end seedbed_typescript.parser.driver.type_doc
