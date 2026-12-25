import Proofs.TypeScript.Parser.DriverClassParameters
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.class_definition

open Spec.TypeScript

private theorem property_eq (k : token.TokenKind) :
    name_role.NameRole.Property.accepts k =
      ok (Initial.NameRole.property.accepts (specTokenKind k)) := by
  obtain ⟨_, eq, rfl⟩ := file.result_of_spec (name_role.NameRole.accepts_spec .Property k)
  exact eq

theorem implements_eq (src : reader.Input) [src.Fresh] (s : full.Parser) (ctx : Initial.Context)
    (pos : Usize) (hm : ctx.mode = specMode s.mode) :
    implements src s pos = ok (Full.classImplements src.spec ctx pos.val) := by
  obtain ⟨item, eq, hs⟩ := file.result_of_spec (reader.scan_doc_spec src pos .Normal s.mode)
  simp only [specGoal, ← hm] at hs
  simp only [implements, eq, Std.bind_ok, Full.classImplements, ← hs]
  cases item with
  | Err => rfl
  | Ok x =>
    simp only [specScan, kind_ne, Std.bind_ok, show specTokenKind .KwImplements = .kwImplements by rfl,
      show (specToken x).kind = specTokenKind x.kind by rfl]
    by_cases follows : specTokenKind x.kind = .kwImplements
    case neg => simp [follows]
    obtain ⟨second, after, seen⟩ :=
      file.result_of_spec (reader.scan_doc_spec src x.span.stop .Normal s.mode)
    simp only [specGoal, ← hm] at seen
    simp only [follows, ↓reduceIte, after, Std.bind_ok, ← seen,
      show (specToken x).span.stop = x.span.stop.val by rfl]
    cases second with
    | Err => rfl
    | Ok y => exact property_eq y.kind

variable {src : reader.Input} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {kw : Token} {mods : Option (Initial.Items Full.Node)} {first : Initial.Derivation}

private theorem after_name_spec [src.Fresh] (h : Started src s t lead ctx mods kw lead.q.pos.val first)
    (u : full.Parser) (r : Reply)
    (answer : dispatch.StagePost (NodeValue src.spec) t r u
      (calls src lead .binding_identifier ctx lead.q.pos.val)) :
    after_name u lead r ⦃ next out => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first
        (Initial.bindReply (Initial.optReply lead.q.pos.val
          (calls src lead .binding_identifier ctx lead.q.pos.val)) fun id p =>
          Full.classParameters src.spec ctx p (calls src lead)
            lead.expression mods kw lead.q.pos.val id))) next out ⦄ := by
  obtain ⟨more, post⟩ := answer
  have grow := h.ext.trans more
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [after_name, h.saved]
      exact pending_spec h.log grow (by rw [post.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [post.2, Initial.optReply, Initial.bindReply_pure, after_name]
        apply WP.spec_bind (parameters_spec (pos := lead.q.pos) («name» := none) (id := none)
          (h.move more post.1) rfl)
        intro k result
        rw [WP.spec_ok]
        exact result
      all_goals
        simp only [after_name, WP.spec_ok]
        apply Delivers.done
        refine ⟨grow, ?_⟩
      case TooLarge => exact post
      all_goals rw [post]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨item, rfl, rfl, _, means⟩, seen⟩ := post
    have advance := Full.Read.incremental_progress (r := .binding_identifier) rfl h.hi hit
    have current := h.push (tr := tr) more advance.1.le advance.2 seen
    have key : Ident src u (some item.id) (some v) :=
      Option.map_eq_some_iff.mpr ⟨v, means, rfl⟩
    rw [hit, Initial.optReply, Full.import_bind_hit, Full.prependReply_append, after_name]
    apply WP.spec_bind (parameters_spec (pos := item.span.stop) current key)
    intro k result
    rw [WP.spec_ok]
    exact result

theorem name_spec [src.Fresh] (h : Started src s t lead ctx mods kw lead.q.pos.val first) :
    «name» src t lead ⦃ next => Delivers src (lead.q.depth.val + 1)
      (nodePost src s (Initial.prependReply first (Full.classNamed src.spec
        ctx lead.q.pos.val (calls src lead) lead.expression mods kw))) next t ⦄ := by
  simp only [«name», implements_eq src t ctx _ h.mode, Std.bind_ok, Full.classNamed,
    Full.classOptionalName]
  split
  · rw [Initial.bindReply_pure]
    exact parameters_spec («name» := none) (id := none) (pos := lead.q.pos) h rfl
  rw [WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t lead.q (.Node .BindingIdentifier) ctx rfl h.mode h.context h.ext.2.1)
  intro r out post
  simp only [driver.resume, resume_class, resume]
  exact after_name_spec h out r post

end seedbed_typescript.parser.driver.class_definition
