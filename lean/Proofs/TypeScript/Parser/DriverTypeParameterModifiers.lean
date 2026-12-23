import Proofs.TypeScript.Parser.DriverArrowKind
import Proofs.TypeScript.Parser.FullModifierList
import Spec.TypeScript.Full.TypeParameterModifiersRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.type_parameter_modifiers

open Spec.TypeScript

def Rel (src : Source) (start : Nat) (out : full.Parser) (pair : Option full.Items × Usize)
    (mods : Option (Initial.Items Full.Node)) (pos : Nat) : Prop :=
  pair.2.val = pos ∧
  match pair.1, mods with
  | none, none => pos = start
  | some ids, some nodes => full.ItemsRel src out ids nodes pos
  | _, _ => False

private theorem name_eq (ctx : Initial.Context) (x : token.Token) :
    arrow_probe.«name» (full.project ctx) x.kind = ok (Full.typeParameterName ctx (specToken x)) :=
  arrow_probe.name_eq ctx x.kind

private theorem lead_eq (ctx : Initial.Context) (x : token.Token) :
    lead (full.project ctx) x.kind = ok (Full.typeModifierLead ctx (specToken x)) := by
  simp only [lead, kind_eq, name_eq ctx x, Std.bind_ok, Full.typeModifierLead,
    show (specToken x).kind = specTokenKind x.kind by rfl,
    show specTokenKind .KwIn = .kwIn by rfl, show specTokenKind .KwConst = .kwConst by rfl]
  by_cases i : specTokenKind x.kind = .kwIn <;>
    by_cases c : specTokenKind x.kind = .kwConst <;> simp [i, c]

theorem read_spec (src : Slice U8) (s : full.Parser) (q : full.Request) (ctx : Initial.Context)
    (hm : ctx.mode = specMode s.mode) (hc : q.context = full.project ctx)
    (h : s.log.Valid) (h32 : U32.max < Usize.max) :
    read src s q ⦃ r out => full.Post (Rel (specSource src) q.pos.val) s r out
      (Full.typeModifiersReply (specSource src) ctx q.pos.val q.depth.val) ⦄ := by
  unfold read Full.typeModifiersReply
  apply WP.spec_bind (scanner.scan_correct src q.pos .Normal s.mode)
  intro first hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases first with
  | Err =>
    erw [WP.spec_ok]
    exact ⟨.refl h, rfl⟩
  | Ok x =>
    simp only [specScan, hc, lead_eq ctx x, Std.bind_ok]
    cases Full.typeModifierLead ctx (specToken x)
    · erw [WP.spec_ok]
      exact ⟨.refl h, none, q.pos.val, {}, rfl, ⟨rfl, rfl⟩, by simp⟩
    let child := { q with context := full.project (ctx.enter .typeParameterModifiers) }
    apply WP.spec_bind (modifier_list.parse_modifier_list_spec src s child
      (ctx.enter .typeParameterModifiers) hm rfl h h32)
    rintro ⟨r, t⟩ ⟨ext, reply⟩
    dsimp only [child] at reply
    cases r with
    | Err e =>
      cases e <;> erw [WP.spec_ok] <;> refine ⟨ext, ?_⟩
      case Miss =>
        refine ⟨none, q.pos.val, {}, ?_, ⟨rfl, rfl⟩, by simp [reply.1]⟩
        rw [reply.2]; rfl
      case TooLarge => exact reply
      all_goals rw [reply]; rfl
    | Ok items =>
      obtain ⟨mods, _, tr, hit, ⟨rfl, resolves⟩, tokens⟩ := reply
      simp only [hit]
      apply WP.spec_bind (scanner.scan_correct src items.span.stop .Normal t.mode)
      intro next hn
      simp only [specGoal, ext.1, ← hm] at hn
      rw [← hn]
      cases next with
      | Err =>
        erw [WP.spec_ok]
        exact ⟨ext, rfl⟩
      | Ok y =>
        simp only [specScan, name_eq ctx y, Std.bind_ok]
        cases Full.typeParameterName ctx (specToken y) <;> erw [WP.spec_ok]
        · exact ⟨ext, rfl⟩
        exact ⟨ext, some mods, items.span.stop.val, _, rfl, ⟨rfl, rfl, resolves⟩, tokens⟩

end seedbed_typescript.parser.driver.type_parameter_modifiers
