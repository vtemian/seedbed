import Proofs.TypeScript.Parser.DriverTypeOperatorOperand
import Proofs.TypeScript.Parser.DriverTypeCursor
import Spec.TypeScript.Full.JSDocPrefixRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_doc

open Spec.TypeScript
open type_operator (Prefix child)


def header (s : full.Parser) (q : full.Request) (x : token.Token) (nullable : Bool) : Head :=
  ⟨child q x, x.span.start, s.log.live, nullable⟩

abbrev read (src : reader.Input) (q : full.Request) (ctx : Initial.Context) (x : token.Token)
    (k : rule.NodeRule) :=
  nodeRun src.spec q.depth.val k ctx x.span.stop.val

abbrev answer (src : reader.Input) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (x : token.Token) (nullable : Bool) (v : Initial.Reply Full.Node) :=
  cursorPost src q.pos.val s (Full.docFinish ctx q.pos.val nullable (specToken x) v)

variable {src : reader.Input} {s t : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {x : token.Token}

private theorem published [src.Fresh] (a : Prefix src s t q ctx x) (nullable : Bool)
    (u : full.Parser) (item : full.Parsed) (value : Full.Node)
    (more : full.Extends t u) (rel : full.NodeRel src.spec u item value item.span.stop.val)
    (advance : x.span.stop.val ≤ item.span.stop.val) :
    finish u (header s q x nullable) item ⦃ next out => Published src.spec u
      (Full.Node.jsdocPrefix ctx nullable x.span.start.val value) item.span.stop.val next out ⦄ := by
  let kind := if nullable then full.Kind.JsDocNullableType item.id false
    else .JsDocNonNullableType item.id false
  let node : full.Node := ⟨⟨x.span.start, item.span.stop⟩, q.context, kind⟩
  let value' := Full.Node.jsdocPrefix ctx nullable x.span.start.val value
  have limits := rel.2.2.bounds
  rw [rel.2.1] at limits
  have bounds : node.span.start.val ≤ node.span.stop.val ∧
      node.span.stop.val ≤ src.spec.bytes.length := ⟨a.bounds.1.trans advance, limits.2⟩
  have means := rel.2.2
  unfold full.Means at means
  have hd : full.decodeNode src.spec (full.decode src.spec u.nodes.val) node =
      some value' := by
    rw [full.decodeNode, ite_eq_left bounds]
    simp only [node, kind, value', Full.Node.jsdocPrefix, a.context, rel.2.1]
    cases nullable <;> simp only [Bool.false_eq_true, ↓reduceIte, means] <;> rfl
  have span : value'.span = specSpan node.span := by
    cases nullable <;> simp only [value', Full.Node.jsdocPrefix, rel.2.1, ↓reduceIte] <;> rfl
  have ready := publish_spec (s := u) more.2.1 a.wide hd span
  have finish_eq : finish u (header s q x nullable) item = publish u node := by
    simp only [finish, header, node, kind]
    cases nullable <;> simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  rw [finish_eq]
  exact ready

private theorem finish_at_spec [src.Fresh] (a : Prefix src s t q ctx x) (nullable : Bool)
    (u : full.Parser) (item : full.Parsed) (value : Full.Node) (cursor : Usize)
    (tr : Initial.Derivation)
    (more : full.Extends t u) (rel : full.NodeRel src.spec u item value item.span.stop.val)
    (advance : x.span.stop.val ≤ item.span.stop.val)
    (gap : item.span.stop.val ≤ cursor.val) (limit : cursor.val ≤ src.spec.bytes.length)
    (tokens : trace.view u.log.entries = trace.view t.log.entries ++ tr.observed) :
    finish_at u (header s q x nullable) item cursor ⦃ next out => Delivers src (q.depth.val + 1)
      (answer src s q ctx x nullable (.hit value cursor.val tr)) next out ⦄ := by
  unfold finish_at
  apply WP.spec_bind (published a nullable u item value more rel advance)
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
  · erw [WP.spec_ok]
    exact Delivers.done ⟨(a.ext.trans more).trans grow, Or.inl size⟩
  erw [WP.spec_ok]
  apply Delivers.done
  have stop : (Full.Node.jsdocPrefix ctx nullable x.span.start.val value).span.stop =
      item.span.stop.val := by cases nullable <;> simp only [Full.Node.jsdocPrefix, ↓reduceIte, rel.2.1] <;> rfl
  refine ⟨(a.ext.trans more).trans grow, _, _, _, rfl, Or.inr
    ⟨⟨p, cursor, rfl, rfl, rfl, built.2⟩, ?_, ?_, limit⟩, ?_⟩
  · erw [stop]
    exact a.lower.trans advance
  · erw [stop]
    exact gap
  · cases nullable <;> simp [same, tokens, a.tokens]

private theorem finish_spec [src.Fresh] (a : Prefix src s t q ctx x) (nullable : Bool)
    (u : full.Parser) (item : full.Parsed) (value : Full.Node) (tr : Initial.Derivation)
    (more : full.Extends t u) (rel : full.NodeRel src.spec u item value item.span.stop.val)
    (advance : x.span.stop.val ≤ item.span.stop.val)
    (tokens : trace.view u.log.entries = trace.view t.log.entries ++ tr.observed) :
    finish u (header s q x nullable) item ⦃ next out => Delivers src (q.depth.val + 1)
      (answer src s q ctx x nullable (.hit value item.span.stop.val tr)) next out ⦄ := by
  apply WP.spec_mono (published a nullable u item value more rel advance)
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
  · exact Delivers.done ⟨(a.ext.trans more).trans grow, Or.inl size⟩
  apply Delivers.done
  refine ⟨(a.ext.trans more).trans grow, _, _, _, rfl, Or.inl ⟨p, rfl, built⟩, ?_⟩
  cases nullable <;> simp [same, tokens, a.tokens]

theorem missing_spec [src.Fresh] (a : Prefix src s t q ctx x) (nullable : Bool) :
    missing t (header s q x nullable) ⦃ next out => Delivers src (q.depth.val + 1)
      (answer src s q ctx x nullable
        (.hit (Full.Node.missingType ctx x.span.stop.val) x.span.stop.val {})) next out ⦄ := by
  unfold missing
  apply WP.spec_bind (annotation.missing_spec src.spec t (child q x)
    ctx a.context a.ext.2.1 a.wide a.bounds.2)
  rintro ⟨result, u⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨p, rfl, built⟩)⟩
  · erw [WP.spec_ok]
    exact Delivers.done ⟨a.ext.trans more, Or.inl size⟩
  have stop : x.span.stop.val = p.span.stop.val := built.1
  have final := finish_spec a nullable u p (Full.Node.missingType ctx x.span.stop.val)
    {} more ⟨rfl, built.2⟩ stop.le (by simp [same])
  rw [← stop] at final
  exact final

private theorem call_spec [src.Fresh] (a : Prefix src s t q ctx x) (nullable : Bool)
    (k : rule.NodeRule) (plain : nodeLike k = true)
    (strict : Full.ranks.strict (rule.decode (.Node k)) = true) (retry : Bool)
    (again : retry = true → ∀ u : full.Parser, Prefix src s u q ctx x →
      Delivers src (q.depth.val + 1) (answer src s q ctx x nullable (read src q ctx x .PrimaryType))
        (.Call (.Node .PrimaryType) (child q x)
          (.Types (.DocOperand (header s q x nullable) false))) u) :
    Delivers src (q.depth.val + 1) (answer src s q ctx x nullable
      (if retry then Initial.choiceReply (read src q ctx x k) (read src q ctx x .PrimaryType)
       else read src q ctx x k))
      (.Call (.Node k) (child q x) (.Types (.DocOperand (header s q x nullable) retry))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (a.children.cursorNode k plain a.mode (q := child q x) a.context a.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.CursorValue src.spec x.span.stop.val) t r u (read src q ctx x k) at post
  obtain ⟨more, reply⟩ := post
  have grow := a.ext.trans more
  rw [resume, resume_type]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_operand, header]
      exact cursor_pending_spec a.valid grow (by rw [reply.2]; cases retry <;> rfl)
    | Parse e =>
      cases e <;> simp only [after_operand]
      case Miss =>
        rw [reply.2]
        cases retry
        · simp only [Bool.false_eq_true, ↓reduceIte, failed, Std.bind_ok, WP.spec_ok]
          exact Delivers.done ⟨grow, rfl⟩
        · simp only [↓reduceIte, request, Std.bind_ok, WP.spec_ok]
          exact again rfl u ⟨a.mode.trans (congrArg specMode more.1.symm), a.context, a.valid,
            a.wide, a.children, grow, reply.1.trans a.tokens, a.lower, a.bounds⟩
      all_goals rw [WP.spec_ok]; apply Delivers.done; refine ⟨grow, ?_⟩
      case TooLarge => exact reply
      all_goals rw [reply]; cases retry <;> rfl
  | Ok value =>
    obtain ⟨v, _, tr, hit, ok, tokens⟩ := reply
    have progress := nodeProgress k strict a.bounds.2 hit
    rcases ok with ⟨item, rfl, rel⟩ | ⟨⟨item, cursor, rfl, rel⟩, advance, gap, limit⟩
    · rw [rel.1] at progress
      rw [hit, rel.1]
      cases retry <;> exact finish_spec a nullable u item v tr more ⟨rfl, rel.2⟩ progress.1.le tokens
    · rw [rel.2.2.1] at advance gap
      have stop : _ = cursor.val := rel.1
      rw [stop] at gap limit
      rw [hit, stop]
      cases retry <;> exact finish_at_spec a nullable u item v cursor tr more rel.2 advance gap limit tokens

theorem request_spec [src.Fresh] (a : Prefix src s t q ctx x) (nullable : Bool)
    (k : rule.NodeRule) (plain : nodeLike k = true)
    (strict : Full.ranks.strict (rule.decode (.Node k)) = true) :
    Delivers src (q.depth.val + 1) (answer src s q ctx x nullable (read src q ctx x k))
      (.Call (.Node k) (child q x) (.Types (.DocOperand (header s q x nullable) false))) t :=
  call_spec a nullable k plain strict false (by intro bad; contradiction)

theorem reference_spec [src.Fresh] (a : Prefix src s t q ctx x) :
    Delivers src (q.depth.val + 1) (answer src s q ctx x false
      (Initial.choiceReply (read src q ctx x .TypeReference) (read src q ctx x .PrimaryType)))
      (.Call (.Node .TypeReference) (child q x) (.Types (.DocOperand (header s q x false) true))) t :=
  call_spec a false .TypeReference rfl rfl true
    (fun _ _ b => request_spec b false .PrimaryType rfl rfl)

end seedbed_typescript.parser.driver.type_doc
