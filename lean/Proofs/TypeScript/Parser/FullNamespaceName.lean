import Proofs.TypeScript.Parser.FullAccessName
import Proofs.TypeScript.Parser.FullExportName
import Spec.TypeScript.Full.ReadNamespaceWordEval
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.namespace_word

open Spec.TypeScript

theorem allowed_name_eq (ctx : Initial.Context) (x : token.Token) (exporting : Bool) :
    allowed_name (full.project ctx) x.kind exporting =
      ok ((if exporting then Full.moduleNameToken (specToken x)
           else Full.typeParameterName ctx (specToken x)) || (specToken x).kind == .eof) := by
  have toEq {m : Result Bool} {v : Bool} (h : m ⦃ r => r = v ⦄) : m = ok v := by
    cases m <;> simp_all
  have role : name_role.NameRole.Ordinary.accepts x.kind =
      ok (Initial.NameRole.ordinary.accepts (specTokenKind x.kind)) :=
    toEq (name_role.NameRole.accepts_spec .Ordinary x.kind)
  have eq (a b : TokenKind) : decide (a = b) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [allowed_name, named.property_word_eq, role, primary.permits_reference_eq,
    Full.moduleNameToken, Full.typeParameterName, kind_eq, Std.bind_ok, eq,
    show specTokenKind x.kind = (specToken x).kind by rfl,
    show specTokenKind .StringLiteral = .stringLiteral by rfl,
    show specTokenKind .Eof = .eof by rfl]
  cases exporting
  · cases Initial.NameRole.ordinary.accepts (specToken x).kind <;>
      cases ctx.permitsReference (specToken x).kind <;> simp
  · cases Full.propertyWord (specToken x) <;> cases ((specToken x).kind == .stringLiteral) <;> simp

private theorem cut_name_spec {src : Source} {s : full.Parser} {answer : Initial.Reply Full.Node}
    {m : Result (core.result.Result full.Parsed error.ParseError × full.Parser)}
    (pos : Usize) (h : m ⦃ r out => full.NodePost src s r out answer ⦄) :
    (do
      let (t, r) ← do
        let (r, t) ← m
        ok (t, r)
      let v ← error.cut r pos
      ok (v, t)) ⦃ r out => full.NodePost src s r out (Initial.cutReply pos.val answer) ⦄ := by
  apply WP.spec_bind (Pₘ := fun p : full.Parser × core.result.Result full.Parsed error.ParseError =>
    full.NodePost src s p.2 p.1 answer)
  · apply WP.spec_bind h
    rintro ⟨r, out⟩ post
    change ok (out, r) ⦃ p => full.NodePost src s p.2 p.1 answer ⦄
    rw [WP.spec_ok]
    exact post
  rintro ⟨out, r⟩ ⟨ext, post⟩
  cases r with
  | Ok p =>
    obtain ⟨n, stop, tr, hit, rel, tokens⟩ := post
    simp [error.cut]
    refine ⟨ext, n, stop, tr, ?_, rel, tokens⟩
    rw [hit]
    rfl
  | Err e =>
    cases e <;> simp [error.cut] <;> refine ⟨ext, ?_⟩
    case Miss => rw [post.2]; rfl
    case TooLarge => exact post
    all_goals rw [post]; rfl

theorem read_namespace_name_spec (src : reader.Input) (s : full.Parser) (q : full.Request)
    (exporting : Bool) (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_namespace_name src s q exporting ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.namespaceNameReply src.spec ctx q.pos.val exporting
        (if exporting then Full.Read.run Full.grammar src.spec q.depth.val .module_export_name ctx q.pos.val
         else Full.Read.run Full.grammar src.spec q.depth.val .identifier_reference ctx q.pos.val)) ⦄ := by
  unfold read_namespace_name
  step as ⟨item, hi⟩
  simp only [specGoal, Full.Read.scan] at hi
  rw [Full.Read.namespaceNameReply, hm, ← hi]
  cases item with
  | Err e =>
    rw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, hc, allowed_name_eq, Std.bind_ok]
    by_cases hp : ((if exporting then Full.moduleNameToken (specToken x)
        else Full.typeParameterName ctx (specToken x)) || (specToken x).kind == .eof) = true
    · simp only [ite_eq_left hp]
      cases exporting <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact cut_name_spec q.pos (primary.read_identifier_reference_spec src s q ctx hm hc h h32)
      · exact cut_name_spec q.pos (named.read_module_export_name_spec src s q ctx hm hc h h32)
    · simp only [ite_eq_right hp, WP.spec_ok]
      exact ⟨.refl h, rfl⟩

theorem namespace_name_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (exporting : Bool)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    namespace_name src s q exporting ⦃ r out => full.NodePost (specSource src) s r out
      (Full.namespaceNameReply (specSource src) ctx q.pos.val exporting
        (if exporting then Initial.run Full.grammar (specSource src) q.depth.val .module_export_name ctx q.pos.val
         else Initial.run Full.grammar (specSource src) q.depth.val .identifier_reference ctx q.pos.val)) ⦄ := by
  rw [namespace_name]
  have active := read_namespace_name_spec ⟨src, none⟩ s q exporting ctx hm hc h h32
  rw [reader.Input.run_plain] at active
  simpa only [Full.Read.namespaceNameReply, reader.Input.spec, Option.map_none,
    Initial.Doc.scan_plain, Full.namespaceNameReply] using! active

end seedbed_typescript.parser.namespace_word
