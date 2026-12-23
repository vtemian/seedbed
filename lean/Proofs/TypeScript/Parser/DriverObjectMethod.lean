import Proofs.TypeScript.Parser.DriverObjectReady
import Proofs.TypeScript.Parser.DriverFunctionTypes
import Proofs.TypeScript.Parser.DriverAccessorStart
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.object_function

open Spec.TypeScript object_entry

variable {src : Slice U8} {s t u : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {mods : Modifiers} {ms : Option full.Items} {first : Initial.Derivation} {start : Usize}
  {key : Full.Node} {n : full.Parsed} {a : Bool} {star : Option text.Span}

def methodLead (s : full.Parser) (q : full.Request) (start : Usize) (ms : Option full.Items)
    (a : Bool) (star : Option text.Span) : Lead :=
  ⟨q, s.log.live, start, ms, .Method a star⟩

def methodBuilder (ctx : Initial.Context) (start : Usize) (mods : Modifiers)
    (star : Option text.Span) (key : Full.Node) (m : object_marks.Marks) : Full.FunctionBuilder :=
  fun ts ps ty => .declaration (Full.Node.method ctx start.val mods
    (full.functionStar (full.project ctx) star) key (object_marks.fields ctx m).1
      (object_marks.fields ctx m).2 ts ps ty)

theorem signature_spec (h : Ready src s t q ctx first) (groups : Mods (specSource src) t ms mods)
    (resolved : full.Means (specSource src) t n.id key) (a : Bool) (star : Option text.Span)
    (m : object_marks.Marks) (lo : start.val ≤ m.pos.val) :
    (do let step ← function_signature.types
          ⟨{q with pos := m.pos}, s.log.live, start, m.pos, a, star.isSome,
            .Method ms star n.id m.question m.bang⟩
        ok (step, t)) ⦃ next u => Nodes src s q
      (Initial.prependReply first (Full.functionTypes (specSource src) ctx m.pos.val q.depth.val
        (call src q) (Full.functionKind a star.isSome) m.pos.val false
        (methodBuilder ctx start mods star key m))) next u ⦄ := by
  let k : function_signature.Key := ⟨{q with pos := m.pos}, s.log.live, start, m.pos, a,
      star.isSome, .Method ms star n.id m.question m.bang⟩
  apply WP.spec_bind (function_signature.types_spec src s t k ctx (Full.functionKind a star.isSome)
    (methodBuilder ctx start mods star key m) first h.mode h.context h.valid h.wide h.children
    rfl h.ext h.tokens lo (Full.functionKind_generator _ _).symm (Full.functionKind_async _ _).symm
    (.method groups resolved))
  intro step result
  rw [WP.spec_ok]
  exact result

private theorem enablesBang (ctx : Initial.Context) :
    core.option.Option.is_none (full.project ctx).class_member = ctx.flags.classMember.isNone := by
  simp only [full.project]
  cases ctx.flags.classMember <;> rfl

theorem method_name (h : Ready src s t q ctx first) (groups : Mods (specSource src) t ms mods)
    (lo : start.val ≤ n.span.stop.val)
    (rel : full.NodeRel (specSource src) t n key n.span.stop.val) (a : Bool)
    (star : Option text.Span) :
    after_name src t (methodLead s q start ms a star) n ⦃ next u => Nodes src s q
      (Initial.prependReply first (Full.methodAfterName (specSource src) ctx n.span.stop.val
        q.depth.val (call src q) (Full.functionKind a star.isSome) start.val mods
        (full.functionStar (full.project ctx) star) key)) next u ⦄ := by
  have bound := rel.2.2.bounds.2
  rw [rel.2.1] at bound
  have enable : core.option.Option.is_none q.context.class_member = ctx.flags.classMember.isNone := by
    rw [h.context, enablesBang]
  simp only [after_name, methodLead, enable, Full.methodAfterName,
    Full.functionKind_generator]
  apply WP.spec_bind (object_marks.read_spec src t n.span.stop ctx.flags.classMember.isNone
    ctx h.mode h.ext.2.1 bound)
  rintro ⟨r, u⟩ ⟨more, result⟩
  have ext := h.ext.trans more
  cases r with
  | Err e =>
    obtain ⟨bad, post⟩ := result
    simp only [failed, Std.bind_ok]
    erw [WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => contradiction
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok m =>
    obtain ⟨tr, hit, advance, _, tokens⟩ := result
    have ready := h.grow more (tr := tr) tokens
    have next := signature_spec ready (groups.grow more) (n := n) (rel.2.2.grow more.2.2.1)
      a star m (lo.trans advance)
    simp only [hit, Full.import_bind_hit, Full.prependReply_append, Full.methodDelimiter]
    cases star with
    | some span =>
      simp only [core.option.Option.is_none, core.option.Option.is_some, Option.isSome,
        ↓reduceIte, Initial.bindReply_pure]
      exact next
    | none =>
      simp only [core.option.Option.is_none, core.option.Option.is_some, Option.isSome,
        Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (scanner.scan_correct src m.pos .Normal u.mode)
      intro item hs
      simp only [specGoal, ← ready.mode] at hs
      rw [← hs]
      cases item with
      | Err e =>
        simp only [WP.spec_ok, failed, Std.bind_ok]
        exact Delivers.done ⟨ext, rfl⟩
      | Ok x =>
        simp only [specScan, signature.ahead_eq, Std.bind_ok,
          show (specToken x).kind = specTokenKind x.kind by rfl]
        cases Full.signatureAhead (specTokenKind x.kind) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact rollback_node h.valid ext
        | true =>
          simp only [↓reduceIte, Initial.bindReply_pure]
          exact next

theorem call_method (h : Ready src s t q ctx first) (groups : Mods (specSource src) t ms mods)
    (low : Lower (specSource src) ctx start q.pos.val) (a : Bool) (star : Option text.Span) :
    (do let step ← name_call (methodLead s q start ms a star)
        ok (step, t)) ⦃ next u => Nodes src s q
      (Initial.prependReply first (Full.methodRead (specSource src) ctx q.pos.val q.depth.val
        (call src q) (Full.functionKind a star.isSome) start.val mods
        (full.functionStar (full.project ctx) star))) next u ⦄ := by
  simp only [name_call, methodLead, Std.bind_ok, WP.spec_ok]
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t q (.Node .PropertyName) ctx rfl h.mode h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.NodeValue (specSource src)) t r u
    (call src q .property_name ctx q.pos.val) at post
  obtain ⟨more, result⟩ := post
  have ext := h.ext.trans more
  simp only [driver.resume, resume_signature, resume, Full.methodRead, Full.functionKind_generator]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      exact pending_spec h.valid ext (by rw [result.2]; cases star <;> rfl)
    | Parse e =>
      cases e
      case Miss =>
        rw [result.2]
        cases star with
        | none =>
          simp only [Std.bind_ok, ↓reduceIte]
          exact rollback_node h.valid ext
        | some =>
          simp only [failed, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact Delivers.done ⟨ext, rfl⟩
      all_goals
        simp only [WP.spec_ok]
        apply Delivers.done
        refine ⟨ext, ?_⟩
      case TooLarge => exact result
      all_goals rw [result]; cases star <;> rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨n, rfl, rel⟩, seen⟩ := result
    rw [rel.1] at hit
    have advance := low.named hit
    simp only [hit, Initial.cutReply, ite_self, Full.import_bind_hit, Full.prependReply_append]
    exact method_name (h.grow more (tr := tr) seen) (groups.grow more) advance
      (key := v) (n := n) ⟨rfl, rel.2⟩ a star

end seedbed_typescript.parser.driver.object_function
