import Proofs.TypeScript.Parser.Whole
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.file

open Spec.TypeScript Spec.TypeScript.Initial

def FileRel (src : Source) (t : tree.Tree) (v : Node) (tr : Derivation) : Prop :=
  t.log.Valid ∧ Means src t.arena t.root v ∧ t.log.tokens.map specToken = tr.tokens

def CapacityLimit (src : Slice U8) (mode : token.Mode) : Prop :=
  ∃ s out, Parser.empty mode = ok s ∧ run_file src s MAX_DEPTH = ok (.Err .TooLarge, out) ∧
    (U32.max < out.arena.nodes.val.length ∨ out.log.live.val = Usize.max)

def FileResult (src : Source) (answer : Reply Node) : Outcome tree.Tree → Prop
  | .Ok t => ∃ v tr, answer = .hit v src.length tr ∧ FileRel src t v tr
  | .Err .Miss | .Err .TooLarge => False
  | .Err .Exhausted => answer = .fail .exhausted
  | .Err (.Lexical e) => answer = .fail (.lexical (specLexError e))
  | .Err (.SyntaxError pos) => answer = .fail (.syntaxError pos.val)

def ParsePost (src : Slice U8) (mode : token.Mode) : Outcome tree.Tree → Prop
  | .Err .TooLarge => CapacityLimit src mode
  | r => FileResult (specSource src) (Initial.parse (specSource src) (specMode mode) MAX_DEPTH.val) r

theorem result_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis i k => exact ((WP.spec_vis i k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem parse_spec (src : Slice U8) (mode : token.Mode) (h32 : U32.max < Usize.max) :
    parse src mode ⦃ r => ParsePost src mode r ⦄ := by
  obtain ⟨s, hs, hm, hv, _, ht, _⟩ := result_of_spec (Parser.parser_empty_spec mode)
  obtain ⟨⟨r, out⟩, hr, _, vo, _, _, h⟩ := result_of_spec (run_file_spec src s MAX_DEPTH hv h32)
  rw [hm] at h
  unfold parse
  rw [hs, Std.bind_ok, hr, Std.bind_ok]
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    cases e with
    | Miss => exact (parse_ne_miss _ _ _ h.2).elim
    | Exhausted => exact h
    | TooLarge => exact ⟨s, out, hs, hr, h⟩
    | Lexical _ | SyntaxError _ => exact h
  | Ok p =>
    obtain ⟨v, tr, hit, ⟨_, means⟩, tokens⟩ := h
    have hend := (parse_trace hit).1
    rw [ht, List.map_nil, List.nil_append] at tokens
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    exact ⟨v, tr, hend ▸ hit, vo, means, tokens⟩

theorem trace_rebuilds_source (src : Slice U8) (mode : token.Mode) (h32 : U32.max < Usize.max)
    (t : tree.Tree) (hp : parse src mode = ok (.Ok t)) :
    Spec.TypeScript.rebuild (specSource src) (t.log.tokens.map specToken) = specSource src := by
  have h := parse_spec src mode h32
  rw [hp, WP.spec_ok] at h
  obtain ⟨v, tr, he, _, _, ht⟩ := h
  rw [ht]
  exact parse_rebuild he

end seedbed_typescript.parser.file
