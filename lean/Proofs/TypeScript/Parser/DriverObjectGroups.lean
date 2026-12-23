import Proofs.TypeScript.Parser.DriverObjectAccessor
import Proofs.TypeScript.Parser.DriverObjectKey
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.object_entry

open Spec.TypeScript

def Origin.scanned (src : Slice U8) (ctx : Initial.Context) (q : full.Request) (o : Origin) : Prop :=
  match o with
  | .Accessor _ => True
  | .Method start | .Data start => ∃ x : token.Token,
      Initial.scan (specSource src) q.pos.val .normal ctx.mode = .ok (specToken x) ∧ start = x.span.start

def Origin.result (src : Slice U8) (ctx : Initial.Context) (q : full.Request) (o : Origin)
    (answer : Initial.Reply Modifiers) : Initial.Reply Full.Node :=
  match o with
  | .Accessor getter =>
    Initial.markReply (Full.accessorTarget getter) (Full.accessorLabel getter) q.pos.val
      (Initial.bindReply answer fun mods p =>
        Full.valueAccessorTail (specSource src) ctx p q.depth.val (call src q) getter mods)
  | .Method start =>
    match answer with
    | .fail why => .fail why
    | .hit mods p tr =>
      Full.methodSelected (specSource src) ctx q.pos.val q.depth.val (call src q) start.val mods p tr
  | .Data start =>
    match answer with
    | .fail why => .fail why
    | .hit mods p tr =>
      Full.dataAfterMods (specSource src) ctx q.pos.val (call src q) start.val mods p tr

def Origin.post (src : Slice U8) (s : full.Parser) (ctx : Initial.Context) (q : full.Request)
    (o : Origin) (answer : Initial.Reply Modifiers) : Post :=
  let ans := o.result src ctx q answer
  match o with
  | .Data _ => cursorPost src q.pos.val s ans
  | .Accessor _ | .Method _ => nodePost src s ans

def Origin.read (src : Slice U8) (ctx : Initial.Context) (q : full.Request) (o : Origin) :=
  match o with
  | .Data _ => Full.objectMods (specSource src) ctx q.pos.val q.depth.val Full.driverRules
  | .Accessor _ | .Method _ =>
    Full.memberMods (specSource src) ctx q.pos.val q.depth.val Full.driverRules

variable {src : Slice U8} {s t : full.Parser} {q : full.Request} {ctx : Initial.Context}
  {o : Origin} {first : Initial.Derivation} {a : full.Items} {v : Initial.Items Full.Node}

theorem after_empty (h : Ready src s t q ctx {}) (hs : o.scanned src ctx q) :
    after_groups src t q ⟨s.log.live, o⟩ none ⦃ next u => Delivers src (q.depth.val + 1)
      (o.post src s ctx q (.hit none q.pos.val {})) next u ⦄ := by
  cases o with
  | Accessor getter =>
    simp only [after_groups, Std.bind_ok, Origin.post, Origin.result, marked, Full.import_bind_hit]
    exact object_function.accessor_spec h .none getter
  | Method start =>
    simp only [after_groups, Std.bind_ok, Origin.post, Origin.result]
    exact object_function.method_spec h .none (Or.inr hs) _
  | Data start =>
    simp only [after_groups, Std.bind_ok, Origin.post, Origin.result]
    apply WP.spec_bind (object_data.start_spec h (Nat.le_refl _) (startByte := start)
      (Or.inr hs) (ms := none) (mods := none) rfl)
    intro k done
    rw [WP.spec_ok]
    exact done

theorem after_hit (h : Ready src s t q ctx first) (hs : o.scanned src ctx q)
    (rel : full.ItemsRel (specSource src) t a v a.span.stop.val)
    (hit : groups.read src q ctx = .hit v a.span.stop.val first) :
    after_groups src t q ⟨s.log.live, o⟩ (some a) ⦃ next u => Delivers src (q.depth.val + 1)
      (o.post src s ctx q (.hit (some v) a.span.stop.val first)) next u ⦄ := by
  obtain ⟨_, top, bound⟩ := Full.modifierGroupsReply_head hit
  have g : object_function.Groups (specSource src) t a.span.stop.val (some a) (some v) :=
    .some rel top bound
  have ready := h.atPos a.span.stop
  cases o with
  | Accessor getter =>
    simp only [after_groups, Std.bind_ok, Origin.post, Origin.result, marked, Full.import_bind_hit]
    exact object_function.accessor_spec ready g getter
  | Method start =>
    obtain ⟨x, scan, rfl⟩ := hs
    have low := Full.objectModifiers_bound scan hit
    simp only [after_groups, Std.bind_ok, Origin.post, Origin.result]
    exact object_function.method_spec ready g (start := x.span.start) (Or.inl low) q.pos.val
  | Data start =>
    obtain ⟨x, scan, rfl⟩ := hs
    have low := Full.objectModifiers_bound scan hit
    have before := Full.leading_bound (s := (specToken x).span)
      (ss := (specToken x).leading.map Trivia.span) (Initial.scan_valid scan).1.1
    simp only [after_groups, Std.bind_ok, Origin.post, Origin.result]
    apply WP.spec_bind (object_data.start_spec ready (before.trans low) (startByte := x.span.start)
      (Or.inl low) g.resolve)
    intro k done
    rw [WP.spec_ok]
    exact done

theorem grouped (h : Ready src s s q ctx {}) (hs : o.scanned src ctx q) :
    (do let next ← groups.begin ⟨s.log.live, q, .Object ⟨s.log.live, o⟩⟩
        ok (next, s)) ⦃ next u => Delivers src (q.depth.val + 1)
      (o.post src s ctx q (Full.objectMods (specSource src) ctx q.pos.val q.depth.val Full.driverRules))
      next u ⦄ := by
  apply groups.begin_spec (q := q) (ctx := ctx)
  refine ⟨h.mode, ?_, h.valid, h.wide, h.children, rfl, ?_, ?_, ?_, ?_⟩
  · intro p
    simp only [groups.Head.at, h.context, groups.child, Std.bind_ok]
    rfl
  · intro t ext ht miss
    unfold groups.read at miss
    rw [Full.objectMods, miss]
    simp only [groups.complete, Initial.optReply]
    exact after_empty (h.same ext ht) hs
  · intro t a v tr ext ht rel hit
    have ready : Ready src s t q ctx tr :=
      ⟨h.mode.trans (congrArg specMode ext.1.symm), h.context, h.valid, h.wide, h.children, ext, ht⟩
    unfold groups.read at hit
    rw [Full.objectMods, hit]
    simp only [groups.complete, Initial.optReply]
    exact after_hit ready hs rel hit
  · intro t e ext ne reply
    unfold groups.read at reply
    cases o <;> simp only [Origin.post] <;> apply Delivers.done <;> refine ⟨ext, ?_⟩ <;>
      cases e <;> first | contradiction | exact reply | rw [Full.objectMods, reply]; rfl
  · intro t target ext eq
    unfold groups.read at eq
    rw [Full.objectMods, eq]
    cases o with
    | Data => exact cursor_pending_spec h.valid ext rfl
    | Accessor | Method => exact pending_spec h.valid ext rfl

theorem begin_spec (h : Ready src s s q ctx {}) (hs : o.scanned src ctx q) :
    «begin» src s q o ⦃ next u => Delivers src (q.depth.val + 1)
      (o.post src s ctx q (o.read src ctx q)) next u ⦄ := by
  have none : core.option.Option.is_none q.context.class_member = ctx.flags.classMember.isNone := by
    simp only [h.context, full.project]
    cases ctx.flags.classMember <;> rfl
  cases o with
  | Data =>
    simp only [«begin», trace.Trace.checkpoint, Std.bind_ok, ↓reduceIte]
    exact grouped h hs
  | Accessor | Method =>
    simp only [«begin», trace.Trace.checkpoint, none, Std.bind_ok,
      Origin.read, Full.memberMods]
    cases ctx.flags.classMember with
    | none =>
      simp only [Option.isNone_none, Option.isSome_none, Bool.false_eq_true, Std.bind_ok, ↓reduceIte]
      exact grouped h hs
    | some =>
      simp only [Option.isNone_some, Option.isSome_some, Bool.false_eq_true, Std.bind_ok, ↓reduceIte]
      exact after_empty h hs

end seedbed_typescript.parser.driver.object_entry
