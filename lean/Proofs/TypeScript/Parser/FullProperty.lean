import Proofs.TypeScript.Parser.FullHeads
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.keyword_head

open Spec.TypeScript

theorem property_or_eof_eq (x : token.Token) :
    property_or_eof x.kind =
      ok (Full.propertyWord (specToken x) || (specToken x).kind == .eof) := by
  have toEq {m : Result Bool} {v : Bool} (h : m ⦃ r => r = v ⦄) : m = ok v := by
    cases m <;> simp_all
  have role : name_role.NameRole.Property.accepts x.kind =
      ok (Initial.NameRole.property.accepts (specTokenKind x.kind)) :=
    toEq (name_role.NameRole.accepts_spec .Property x.kind)
  have eq (a b : TokenKind) : decide (a = b) = (a == b) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [property_or_eof, Full.propertyWord, kind_eq, role, Std.bind_ok, eq,
    show (specToken x).kind = specTokenKind x.kind by rfl,
    show specTokenKind .PrivateIdentifier = .privateIdentifier by rfl,
    show specTokenKind .Eof = .eof by rfl]
  cases (specTokenKind x.kind == .privateIdentifier) <;>
    cases Initial.NameRole.property.accepts (specTokenKind x.kind) <;> rfl

theorem read_required_property_spec (src : reader.Input) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read_required_property src s q ⦃ r out => full.NodePost (specSource src.src) s r out
      (Full.Read.requiredPropertyReply src.spec ctx q.pos.val
        (Full.Read.run Full.grammar src.spec q.depth.val .identifier_or_keyword ctx q.pos.val)) ⦄ := by
  unfold read_required_property
  step as ⟨item, hi⟩
  simp only [specGoal, Full.Read.scan] at hi
  rw [Full.Read.requiredPropertyReply, hm, ← hi]
  cases item with
  | Err e =>
    simp only [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, property_or_eof_eq, Std.bind_ok]
    by_cases hp : (Full.propertyWord (specToken x) || (specToken x).kind == .eof) = true
    · simp only [ite_eq_left hp]
      apply WP.spec_bind (read_identifier_or_keyword_spec src s q ctx hm hc h h32)
      rintro ⟨r, out⟩ ⟨ext, post⟩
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
    · simp only [ite_eq_right hp, WP.spec_ok]
      exact ⟨.refl h, rfl⟩

theorem required_property_spec (src : Slice U8) (s : full.Parser) (q : full.Request)
    (ctx : Initial.Context) (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    required_property src s q ⦃ r out => full.NodePost (specSource src) s r out
      (Full.requiredPropertyReply (specSource src) ctx q.pos.val
        (Initial.run Full.grammar (specSource src) q.depth.val .identifier_or_keyword ctx q.pos.val)) ⦄ := by
  rw [required_property]
  have active := read_required_property_spec ⟨src, none⟩ s q ctx hm hc h h32
  rw [reader.Input.run_plain] at active
  simpa only [Full.Read.requiredPropertyReply, reader.Input.spec, Option.map_none,
    Initial.Doc.scan_plain, Full.requiredPropertyReply] using! active

end seedbed_typescript.parser.keyword_head
