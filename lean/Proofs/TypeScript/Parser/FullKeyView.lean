import Proofs.TypeScript.Parser.FullKeyEqual
import Proofs.TypeScript.Parser.FullCheckHandle
import Spec.TypeScript.Full.CheckKeyRoute
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.check_key_view

open Spec.TypeScript
open check_view
open Full.SourceKey

private def spelling : Full.SourceKey.Spelling → check_keys.Spelling
  | .raw => .Raw
  | .scalar => .Scalar
  | .privateName => .Private
  | .identifier => .Identifier
  | .quoted => .Quoted
  | .template => .Template

private theorem round_trip (how : Full.SourceKey.Spelling) : (spelling how).view = how := by
  cases how <;> rfl

private def by_route (src : Slice U8) (s : text.Span) : Route → Result Direct
  | .text mode => do
    let x ← check_keys.read src s (spelling mode)
    ok (.Public x)
  | .privateName => do
    let x ← check_keys.read src s .Private
    ok (.Private x)
  | .numeric => ok .Numeric
  | .computed => ok .Computed
  | .missing => ok (.Public none)

private theorem dispatch_eq (src : Slice U8) (info : Header) :
    direct src info = by_route src info.span (route info.tag.view) := by
  obtain ⟨tag, span, flags⟩ := info
  cases tag <;> (repeat' refine Eq.trans (Std.bind_ok _ _) ?_) <;> rfl

inductive Direct.Valid (src : Slice U8) (n : Full.Node) : Direct → Prop
  | named {out} (publicKey : n.kind ≠ .privateIdentifier)
      (written : n.kind ≠ .computedPropertyName)
      (data : check_keys.Valid src out (n.propertyKey (specSource src))) :
      Direct.Valid src n (.Public out)
  | secret {out} (privateKey : n.kind = .privateIdentifier)
      (data : check_keys.Valid src out (value (specSource src) n.span .privateName)) :
      Direct.Valid src n (.Private out)
  | number (tag : n.kind = .numericLiteral) : Direct.Valid src n .Numeric
  | expression (tag : n.kind = .computedPropertyName) : Direct.Valid src n .Computed

theorem direct_spec (src : Slice U8) {info : Header} {n : Full.Node} (h : HeaderRel info n) :
    direct src info ⦃ r => Direct.Valid src n r ⦄ := by
  rw [dispatch_eq, h.tag]
  cases active : route n.kind with
  | text how =>
    obtain ⟨ne, key⟩ := text_key (specSource src) active
    rw [by_route]
    apply WP.spec_bind (check_keys.read_spec src info.span (spelling how))
    intro got ok
    rw [round_trip, h.span, ← key] at ok
    exact (WP.spec_ok _).mpr (.named ne (fun eq => by
      rw [(computed_iff _).mpr eq] at active
      contradiction) ok)
  | privateName =>
    rw [by_route]
    apply WP.spec_bind (check_keys.read_spec src info.span .Private)
    intro got ok
    rw [h.span] at ok
    exact (WP.spec_ok _).mpr (.secret ((private_iff _).mp active) ok)
  | numeric => exact (WP.spec_ok _).mpr (.number ((numeric_iff _).mp active))
  | computed => exact (WP.spec_ok _).mpr (.expression ((computed_iff _).mp active))
  | missing =>
    obtain ⟨ne, key⟩ := missing_key (specSource src) active
    apply (WP.spec_ok _).mpr
    apply Direct.Valid.named ne (fun eq => by
      rw [(computed_iff _).mpr eq] at active
      contradiction)
    rw [key]
    exact .none

theorem public_member {src : Slice U8} {owner n : Full.Node} {out : Option check_keys.Key}
    (found : owner.atRole "name" = some n) (h : Direct.Valid src n (.Public out)) :
    owner.memberKey (specSource src) =
      (n.propertyKey (specSource src)).map (fun xs => (false, xs)) ∧
    check_keys.Valid src out (n.propertyKey (specSource src)) := by
  cases h with
  | named ne _ data => exact ⟨member_public _ found ne, data⟩

theorem private_member {src : Slice U8} {owner n : Full.Node} {out : Option check_keys.Key}
    (found : owner.atRole "name" = some n) (h : Direct.Valid src n (.Private out)) :
    owner.memberKey (specSource src) =
      (value (specSource src) n.span .privateName).map (fun xs => (true, xs)) ∧
    check_keys.Valid src out (value (specSource src) n.span .privateName) := by
  cases h with
  | secret eq data => exact ⟨member_private _ found eq, data⟩

end seedbed_typescript.parser.full.check_key_view
