import Proofs.TypeScript.Parser.DriverObjectValue
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.object_data

open Spec.TypeScript object_entry

variable {src : Slice U8} {s t u : full.Parser} {lead : Lead} {ctx : Initial.Context}
  {mods : Modifiers} {key : Full.Node} {first : Initial.Derivation} {pos : Nat}
  {n : full.Parsed} {f : full.ObjectField} {m : object_marks.Marks}

def namedReply (src : Slice U8) (ctx : Initial.Context) (pos : Nat) (lead : Lead)
    (mods : Modifiers) (first : Initial.Derivation) :=
  Full.dataNamed (specSource src) ctx pos (call src lead.q) lead.start.val mods lead.q.pos.val first

def KeyReply (src : Slice U8) (ctx : Initial.Context) (pos : Nat) (lead : Lead)
    (mods : Modifiers) (first : Initial.Derivation) (short : Bool) (key : Full.Node) (p : Nat)
    (again : Initial.Reply Full.Node) : Initial.Reply Full.Node :=
  match Full.objectMarks (specSource src) ctx p true with
  | .fail why => .fail why
  | .hit marks q tr =>
    let data : Full.ObjectField := ⟨lead.start.val, mods, key, marks.1, marks.2⟩
    if short then Full.dataTail (specSource src) ctx pos (call src lead.q) data q (first.append tr) again
    else Initial.prependReply (first.append tr)
      (Initial.bindReply (Initial.cutReply q (Full.importToken (specSource src) ctx q .colon))
        fun _ v => Full.dataValue ctx v (call src lead.q) data none)

theorem bare_spec (h : Ready src s t lead.q ctx first)
    (groups : Mods (specSource src) t lead.mods mods)
    (resolved : full.Means (specSource src) t f.name key)
    (stop : Usize) (lo : lead.start.val ≤ stop.val) (hi : stop.val ≤ (specSource src).length) :
    publish t ⟨⟨lead.start, stop⟩, lead.q.context,
      .ShorthandPropertyAssignment lead.mods f none none⟩ ⦃ next u =>
      Data src s lead.q pos (.hit ((field ctx lead.start mods key f).bare ctx stop.val)
        stop.val first) next u ⦄ := by
  let node : full.Node :=
    ⟨⟨lead.start, stop⟩, lead.q.context, .ShorthandPropertyAssignment lead.mods f none none⟩
  let value := (field ctx lead.start mods key f).bare ctx stop.val
  have hd : full.decodeNode (specSource src) (full.decode (specSource src) t.nodes.val)
      node = some value := by
    unfold Mods at groups
    unfold full.Means at resolved
    rw [full.decodeNode, ite_eq_left ⟨lo, hi⟩]
    simp only [node, h.context, full.resolveShortValue, groups, resolved]
    rfl
  apply WP.spec_mono (publish_spec h.ext.2.1 h.wide hd rfl)
  rintro ⟨next, out⟩ ⟨grow, same, (⟨rfl, size⟩ | ⟨item, rfl, rel⟩)⟩
  · exact Delivers.done ⟨h.ext.trans grow, Or.inl size⟩
  exact Delivers.done ⟨h.ext.trans grow, _, _, _, rfl, Or.inl ⟨item, rfl, rel⟩,
    by rw [same]; exact h.tokens⟩

abbrev Again (src : Slice U8) (s t : full.Parser) (lead : Lead) (short : Bool)
    (pos : Nat) (again : Initial.Reply Full.Node) :=
  short = true → ∀ u, full.Extends t u → named u lead ⦃ next out =>
    Data src s lead.q pos again next out ⦄

theorem finish_key_spec {short : Bool} {again : Initial.Reply Full.Node}
    (h : Ready src s t lead.q ctx first) (saved : lead.saved = s.log.live)
    (groups : Mods (specSource src) t lead.mods mods)
    (rel : full.NodeRel (specSource src) t n key n.span.stop.val)
    (before : pos ≤ n.span.stop.val) (lo : lead.start.val ≤ n.span.stop.val)
    (retry : Again src s t lead short pos again) :
    finish_key src t lead short n ⦃ next u => Data src s lead.q pos
      (KeyReply src ctx pos lead mods first short key n.span.stop.val again) next u ⦄ := by
  have bound := rel.2.2.bounds.2
  rw [rel.2.1] at bound
  unfold finish_key KeyReply
  apply WP.spec_bind (object_marks.read_spec src t n.span.stop true ctx h.mode h.ext.2.1 bound)
  rintro ⟨r, u⟩ ⟨more, result⟩
  have ext := h.ext.trans more
  cases r with
  | Err e =>
    obtain ⟨bad, post⟩ := result
    simp only [failed, Std.bind_ok, WP.spec_ok]
    apply Delivers.done
    refine ⟨ext, ?_⟩
    cases e
    case Miss => contradiction
    case TooLarge => exact post
    all_goals rw [post]; rfl
  | Ok m =>
    obtain ⟨tr, hit, advance, hi, tokens⟩ := result
    have ready := h.grow more tokens
    have hm := groups.grow more
    have low := lo.trans advance
    have pre := before.trans advance
    have keyRel : full.Means (specSource src) u n.id key := rel.2.2.grow more.2.2.1
    rw [hit]
    apply WP.spec_bind (scanner.scan_correct src m.pos .Normal u.mode)
    intro item hs
    simp only [specGoal, ← ready.mode] at hs
    cases item with
    | Err e =>
      cases short <;>
        simp only [Full.dataTail, Full.importToken, ← hs, specScan, Bool.false_eq_true, ↓reduceIte,
          failed, Std.bind_ok, WP.spec_ok] <;> exact Delivers.done ⟨ext, rfl⟩
    | Ok x =>
      have take := fun (e : Option text.Span) =>
        operand_spec (f := ⟨n.id, m.question, m.bang⟩) ready saved hm keyRel e
          (marker := x) hs.symm pre low
      have colon : specTokenKind .Colon = .colon := rfl
      have eq : specTokenKind .Equal = .equal := rfl
      have kind : (specToken x).kind = specTokenKind x.kind := rfl
      cases short with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, kind_ne, kind_eq, Std.bind_ok, Full.importToken,
          ← hs, specScan, Bool.false_and, colon, kind]
        by_cases co : specTokenKind x.kind = .colon
        · simp only [co, ↓reduceIte, decide_true, Bool.false_eq_true, Full.import_cut_hit, Full.import_bind_hit,
            Full.prependReply_append]
          exact take none
        simp only [ite_eq_right co, decide_eq_false co, Bool.false_eq_true, ↓reduceIte, failed,
          Std.bind_ok, WP.spec_ok]
        exact Delivers.done ⟨ext, rfl⟩
      | true =>
        simp only [Full.dataTail, ← hs, specScan, kind_eq, Std.bind_ok, Bool.true_and, eq, colon,
          kind, decide_eq_true_eq, ↓reduceIte]
        by_cases co : specTokenKind x.kind = .colon
        · simp only [co, reduceCtorEq, ↓reduceIte]
          exact retry rfl u more
        simp only [ite_eq_right co, ↓reduceIte, Data, dataMarked]
        by_cases isEq : specTokenKind x.kind = .equal
        · simp only [ite_eq_left isEq, ↓reduceIte, dataMarked]
          exact take (some x.span)
        simp only [ite_eq_right isEq, ↓reduceIte, dataMarked]
        exact bare_spec (f := ⟨n.id, m.question, m.bang⟩) ready hm keyRel m.pos low hi

end seedbed_typescript.parser.driver.object_data
