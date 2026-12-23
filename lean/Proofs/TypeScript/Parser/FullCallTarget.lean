import Proofs.TypeScript.Parser.FullMeaning
import Spec.TypeScript.Full.Rules.Call

namespace seedbed_typescript.parser.full

open Spec.TypeScript

private theorem keyword_target {r : Rule} {entry : Option (Full.Leaf r)} {span : Span}
    {flags : Full.Flags} {v : Full.Node}
    (h : Full.keywordNode entry span flags = some v) : v.callTarget none = (v, none) := by
  unfold Full.keywordNode at h
  obtain ⟨⟨_, _, kind, _⟩, _, fields⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, valid, rfl⟩ := Option.map_eq_some_iff.mp fields
  cases kind <;> first | rfl | cases valid

theorem Means.callTarget {src : Source} {a : Parser} {i : NodeId} {v : Full.Node}
    (h : Means src a i v) : v.callTarget none = (v, none) := by
  obtain ⟨n, _, hd⟩ := h.lookup
  unfold decodeNode at hd
  split at hd
  next =>
    cases hk : n.kind <;> simp only [hk] at hd
    case Operator =>
      obtain ⟨op, _, rfl⟩ := Option.map_eq_some_iff.mp hd
      cases op <;> rfl
    all_goals first
      | cases hd; rfl
      | obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hd; rfl
      | exact keyword_target hd
      | obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨_, _, h₂⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨_, _, h₃⟩ := Option.bind_eq_some_iff.mp h₂
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h₃
        rfl
      | obtain ⟨_, _, h₁⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨_, _, h₂⟩ := Option.bind_eq_some_iff.mp h₁
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h₂
        rfl
      | obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hd
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc
        rfl
      | obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hd
        unfold decodeUnary at hc
        split at hc <;> cases hc; rfl
      | obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hd
        unfold decodePostfix at hc
        split at hc <;> cases hc; rfl
      | obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp hd
        unfold decodeMeta at hc
        split at hc
        · cases hc; rfl
        · split at hc <;> cases hc; rfl
  next => contradiction

end seedbed_typescript.parser.full
