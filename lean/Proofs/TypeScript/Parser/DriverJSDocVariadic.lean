import Proofs.TypeScript.Parser.DriverJSDocSuffix
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.jsdoc_type

open Spec.TypeScript

def operandPos (head : Head) : Option token.Token → Usize
  | none => head.q.pos
  | some d => d.span.stop

def Leading (s t : full.Parser) (head : Head) : Option token.Token → Prop
  | none => t.log.entries = s.log.entries
  | some d => t.log.entries = s.log.entries ++ [trace.blank d] ∧ head.q.pos.val ≤ d.span.stop.val ∧
      d.span.start.val ≤ d.span.stop.val

def wrapped (ctx : Initial.Context) (value : Full.Node) : Option token.Token → Full.Node
  | none => value
  | some d => Full.Node.inContext ctx ⟨d.span.start.val, value.span.stop⟩
      .jSDocVariadicType (.child value .nil)

def leadingTrace (head : Head) (stop : Nat) (tr : Initial.Derivation) :
    Option token.Token → Initial.Derivation
  | none => { tr with marks := ⟨.jsdoc_parameter_type, "type", head.q.pos.val, stop⟩ :: tr.marks }
  | some d => ⟨specToken d :: tr.tokens,
      ⟨.jsdoc_parameter_type, "variadic", head.q.pos.val, stop⟩ :: tr.marks⟩

def marked (head : Head) (ctx : Initial.Context) (dots : Option token.Token)
    (answer : Initial.Reply Full.Node) : Initial.Reply Full.Node :=
  match dots with
  | none => Initial.markReply .jsdoc_parameter_type "type" head.q.pos.val answer
  | some d => Full.jsdocDots ctx head.q.pos.val (specToken d) answer

variable {src : reader.Input} {s t u : full.Parser} {head : Head} {ctx : Initial.Context}
    {dots : Option token.Token} {item : cursor.Read} {value : Full.Node}
    {p : Nat} {tr : Initial.Derivation}

theorem marked_hit :
    marked head ctx dots (.hit value p tr) =
      .hit (wrapped ctx value dots) p (leadingTrace head p tr dots) := by
  cases dots <;> rfl

theorem Leading.tokens (pre : Leading s t head dots)
    (trace : seedbed_typescript.trace.view u.log.entries = seedbed_typescript.trace.view t.log.entries ++ tr.observed) (stop : Nat) :
    seedbed_typescript.trace.view u.log.entries = seedbed_typescript.trace.view s.log.entries ++ (leadingTrace head stop tr dots).observed := by
  cases dots with
  | none => simp [trace, show t.log.entries = s.log.entries from pre, leadingTrace]
  | some d =>
    obtain ⟨ht, _, _⟩ := pre
    simp [trace, ht, leadingTrace]

theorem Ready.variadic_spec (a : Ready src s head ctx)
    (pre : Leading s t head dots) (ext : full.Extends s u)
    (valid : item.Valid src.spec.bytes (operandPos head dots).val u value p) :
    variadic u head item (dots.map (·.span)) ⦃ r out =>
      full.Extends u out ∧ out.log = u.log ∧
      ((r = .Err .TooLarge ∧ U32.max < out.nodes.val.length) ∨
        ∃ next : cursor.Read, r = .Ok next ∧
          next.Valid src.spec.bytes head.q.pos.val out (wrapped ctx value dots) p) ⦄ := by
  cases dots with
  | none =>
    simp only [Option.map_none, variadic, WP.spec_ok]
    exact ⟨.refl ext.2.1, rfl, Or.inr ⟨item, rfl, valid⟩⟩
  | some d =>
    obtain ⟨_, lo, start⟩ := pre
    let node : full.Node := ⟨⟨d.span.start, item.node.span.stop⟩, head.q.context,
      .JsDocVariadicType item.node.id⟩
    have bounds : node.span.start.val ≤ node.span.stop.val ∧
        node.span.stop.val ≤ src.spec.bytes.length :=
      ⟨start.trans valid.lo, valid.gap.trans valid.bound⟩
    have means := valid.node_rel.2.2
    unfold full.Means at means
    have hd : full.decodeNode src.spec.bytes (full.decode src.spec.bytes u.nodes.val) node =
        some (wrapped ctx value (some d)) := by
      rw [full.decodeNode, ite_eq_left bounds]
      simp only [node, a.context, means, wrapped, valid.node_rel.2.1]
      rfl
    have span : (wrapped ctx value (some d)).span = specSpan node.span := by
      simp only [wrapped, valid.node_rel.2.1]
      rfl
    simp only [variadic, Option.map_some]
    apply WP.spec_bind (driver.push_spec (s := u) ext.2.1 a.wide hd span)
    rintro ⟨r, out⟩ ⟨more, same, (⟨rfl, size⟩ | ⟨node', rfl, rel⟩)⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨more, same, size⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    exact ⟨more, same, valid.replace lo rel⟩

end seedbed_typescript.parser.driver.jsdoc_type
