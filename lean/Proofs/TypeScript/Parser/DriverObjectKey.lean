import Proofs.TypeScript.Parser.DriverObjectEnd
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.object_data

open Spec.TypeScript object_entry

variable {src : Slice U8} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {mods : Modifiers} {key : Full.Node} {first : Initial.Derivation} {pos : Nat}
  {n : full.Parsed}

structure Front (src : Slice U8) (s t : full.Parser) (lead : Lead)
    (ctx : Initial.Context) (mods : Modifiers) (first : Initial.Derivation) (pos : Nat) :
    Prop extends Ready src s t lead.q ctx first where
  saved : lead.saved = s.log.live
  before : pos ≤ lead.q.pos.val
  lower : Lower (specSource src) ctx lead.start lead.q.pos.val
  groups : Mods (specSource src) t lead.mods mods

theorem call_named (h : Front src s t lead ctx mods first pos) :
    Data src s lead.q pos (namedReply src ctx pos lead mods first)
      (.Call (.Node .PropertyName) lead.q (.Signatures (.FieldKey lead false))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t lead.q (.Node .PropertyName) ctx rfl h.mode h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.NodeValue (specSource src)) t r u
    (call src lead.q .property_name ctx lead.q.pos.val) at post
  obtain ⟨more, result⟩ := post
  have ext := h.ext.trans more
  simp only [resume, resume_signature, after_key, Bool.false_eq_true, ↓reduceIte,
    Data, namedReply, Full.dataNamed, dataMarked, h.saved]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [h.saved]
      exact cursor_pending_spec h.valid ext (by rw [result.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        simp only [result.2, Initial.bindReply, Initial.prependReply, Bool.false_eq_true,
          ↓reduceIte, h.saved]
        exact paren_arrow.rollback_spec h.valid ext
      all_goals
        simp only [WP.spec_ok]
        apply Delivers.done
        refine ⟨ext, ?_⟩
      case TooLarge => exact result
      all_goals rw [result]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨n, rfl, rel⟩, seen⟩ := result
    rw [rel.1] at hit
    have low := h.lower.named hit
    have before := h.before.trans (Initial.run_hit_le hit)
    have ready := h.toReady.grow more (tr := tr) seen
    have done := finish_key_spec (short := false) (again := .fail .miss)
      ready h.saved (h.groups.grow more) ⟨rfl, rel.2⟩ before low (by intro bad; cases bad)
    simp only [hit, Full.import_bind_hit, Full.prependReply_append]
    cases eq : Full.objectMarks (specSource src) ctx n.span.stop.val true with
    | fail why => simp only [KeyReply, eq] at done; exact done
    | hit marks p trail =>
      simp only [KeyReply, eq, Bool.false_eq_true, ↓reduceIte] at done
      rw [Full.import_bind_hit, Full.prependReply_append]
      exact done

theorem replay (h : Front src s t lead ctx mods first pos) (same : lead.before = t.log.live)
    (more : full.Extends t u) :
    named u lead ⦃ next out => Data src s lead.q pos
      (namedReply src ctx pos lead mods first) next out ⦄ := by
  rw [named, same]
  apply WP.spec_bind (trace.Trace.rollback h.ext.2.1 more.2.1 more.2.2.2)
  rintro log ⟨valid, _, tokens⟩
  have grow : full.Extends t {u with log} := ⟨more.1, valid, more.2.2.1, by simp [tokens]⟩
  rw [WP.spec_ok]
  exact call_named ⟨h.toReady.same grow tokens, h.saved, h.before, h.lower, h.groups.grow grow⟩

private theorem branches (src : Slice U8) (ctx : Initial.Context) (pos : Nat)
    (lead : Lead) (mods : Modifiers) (first tr : Initial.Derivation) (v : Full.Node) (p : Nat)
    (hit : call src lead.q .identifier_reference ctx lead.q.pos.val = .hit v p tr) :
    Full.dataAfterMods (specSource src) ctx pos (call src lead.q) lead.start.val mods
        lead.q.pos.val first =
      KeyReply src ctx pos lead mods (first.append tr) true v p
        (namedReply src ctx pos lead mods first) := by
  rw [Full.dataAfterMods, hit, KeyReply]
  cases Full.objectMarks (specSource src) ctx p true <;>
    simp [namedReply, Initial.Derivation.append]

theorem call_short (h : Front src s t lead ctx mods first pos) (same : lead.before = t.log.live) :
    Data src s lead.q pos
      (Full.dataAfterMods (specSource src) ctx pos (call src lead.q) lead.start.val mods lead.q.pos.val first)
      (.Call (.Node .IdentifierReference) lead.q (.Signatures (.FieldKey lead true))) t := by
  apply Delivers.call (Nat.lt_succ_self _)
    (h.children t lead.q (.Node .IdentifierReference) ctx rfl h.mode h.context h.ext.2.1)
  intro r u post
  change dispatch.StagePost (dispatch.NodeValue (specSource src)) t r u
    (call src lead.q .identifier_reference ctx lead.q.pos.val) at post
  obtain ⟨more, result⟩ := post
  have ext := h.ext.trans more
  simp only [resume, resume_signature, after_key]
  cases r with
  | Err err =>
    cases err with
    | Pending target =>
      simp only [h.saved]
      exact cursor_pending_spec h.valid ext (by rw [Full.dataAfterMods, result.2]; rfl)
    | Parse e =>
      cases e
      case Miss =>
        simp only [Full.dataAfterMods, result.2, ↓reduceIte]
        exact replay h same more
      all_goals
        simp only [WP.spec_ok]
        apply Delivers.done
        refine ⟨ext, ?_⟩
      case TooLarge => exact result
      all_goals rw [Full.dataAfterMods, result]; rfl
  | Ok x =>
    obtain ⟨v, _, tr, hit, ⟨n, rfl, rel⟩, seen⟩ := result
    rw [rel.1] at hit
    rw [branches src ctx pos lead mods first tr v _ hit]
    exact finish_key_spec (h.toReady.grow more seen) h.saved (h.groups.grow more)
      (n := n) ⟨rfl, rel.2⟩ (h.before.trans (Initial.run_hit_le hit)) (h.lower.reference hit)
      (fun _ _ extend => replay h same (more.trans extend))

theorem start_spec {q : full.Request} {startByte : Usize} {ms : Option full.Items}
    (h : Ready src s t q ctx first) (before : pos ≤ q.pos.val)
    (low : Lower (specSource src) ctx startByte q.pos.val) (groups : Mods (specSource src) t ms mods) :
    start t q s.log.live startByte ms ⦃ next => Data src s q pos
      (Full.dataAfterMods (specSource src) ctx pos (call src q) startByte.val mods q.pos.val first)
        next t ⦄ := by
  simp only [start, trace.Trace.checkpoint, Std.bind_ok, WP.spec_ok]
  exact call_short (lead := ⟨q, s.log.live, startByte, ms, t.log.live⟩)
    ⟨h, rfl, before, low, groups⟩ rfl

end seedbed_typescript.parser.driver.object_data
