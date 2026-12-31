import Proofs.Parser.FileRefusal
import Proofs.Parser.FileSide
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def FileAgrees (source : Slice U8) (tokens : Slice token.Token) :
    core.result.Result tree.Tree error.ParseError → Prop
  | .Ok t => ∃ ns e,
      (∃ n₀, ∀ n, n₀ ≤ n →
        Spec.parseFile (specSrc source) (tokens.val.map specTok) n =
          some (.matched (.node (.module ns)) e)) ∧
      Means (treeView t) t.root (.module ns) ∧ t.root.val < t.nodes.val.length ∧
      0 < e ∧ e ≤ ((tokens.val.map specTok).filter Spec.isSignificant).length ∧
      ((tokens.val.map specTok).filter Spec.isSignificant)[e - 1]?.map (·.kind) =
        some .EndOfFile
  | .Err (.InvalidSyntax _) => ∃ n₀, ∀ n, n₀ ≤ n →
      Spec.parseFile (specSrc source) (tokens.val.map specTok) n = some .noMatch ∨
      Spec.parseFile (specSrc source) (tokens.val.map specTok) n = some .error
  | .Err (.TooDeep _) =>
      Spec.parseFile (specSrc source) (tokens.val.map specTok) (MAX_DEPTH.val / 2) = none
  | .Err .TooLarge => True

theorem endsEof_of_spec (toks : alloc.vec.Vec token.Token)
    (h : Spec.endsWithEndOfFile (specToks toks) = true) : EndsEof toks := by
  unfold Spec.endsWithEndOfFile specToks at h
  cases hl : (List.map specTok toks.val).getLast? with
  | none => rw [hl] at h; simp at h
  | some t =>
    rw [hl] at h
    simp only [decide_eq_true_eq] at h
    rw [List.getLast?_map] at hl
    cases hg : toks.val.getLast? with
    | none => rw [hg] at hl; simp at hl
    | some u =>
      rw [hg] at hl
      simp only [Option.map_some, Option.some.injEq] at hl
      have hne : toks.val.length ≠ 0 := by
        intro h0
        rw [List.length_eq_zero_iff.mp h0] at hg
        simp at hg
      have hlt : 0 < toks.val.length := Nat.pos_of_ne_zero hne
      refine ⟨hlt, ?_⟩
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_one_lt hne)] at hg
      have hu : toks.val[toks.val.length - 1] = u := Option.some.inj hg
      rw [hu]
      rw [← hl] at h
      simpa [specTok] using h

theorem parse_significant_correct (source : Slice U8) (tokens : Slice token.Token)
    (sig : alloc.vec.Vec token.Token) (hs : sig.val = tokens.val.filter Significant)
    (h32 : U32.max < Usize.max) (hlen : tokens.length + 2 ≤ Usize.max) :
    parse_significant source sig ⦃ r => match r with
      | .Ok pair => FileAgrees source tokens (.Ok pair.1) ∧
          NoPatternsIfFalse pair.1 pair.2.1 ∧ pair.2.2.val = sig.val
      | .Err e => FileAgrees source tokens (.Err e) ⦄ := by
  unfold parse_significant
  rw [← start_significant_eq tokens sig hs]
  step with start_parser_correct tokens h32 hlen as ⟨r0, h0⟩
  step as ⟨cf, hcf⟩
  cases cf with
  | Continue v =>
    have hr0 : r0 = .Ok v := by simpa [unbranch] using hcf
    rw [hr0] at h0
    obtain ⟨hsig, hc, hgood, hroom, hveq, hu, hml⟩ := h0
    have hsigspec : specToks v.tokens = (tokens.val.map specTok).filter Spec.isSignificant := by
      unfold specToks
      rw [hsig, List.filter_map]
      rfl
    have hfile : ∀ n, Spec.parseFile (specSrc source) (tokens.val.map specTok) n =
        Spec.parseRule Spec.pythonGrammar (specSrc source) (specToks v.tokens) n .file 0 := by
      intro n
      rw [hsigspec] at hc ⊢
      simp [Spec.parseFile, hc]
    have hstat : ∀ n, Spec.parseRule Spec.pythonGrammar (specSrc source) (specToks v.tokens) n
        .statements 0 = none → Spec.parseFile (specSrc source) (tokens.val.map specTok) n =
        none := fun n h => by
      rw [hfile]
      exact statements_none_file_none _ _ n h
    have he := endsEof_of_spec v.tokens hc
    have hst := start_state source v.tokens v.openers v.memo hgood.2.2.openers hu hgood.2.2.memo
      h32 hroom.2.1 hroom.2.2
    obtain ⟨_, _, hmc, hms⟩ := hst
    have hview : viewOf v = viewOf ⟨v.tokens, v.openers, emptyTree, v.memo, false⟩ := congrArg viewOf hveq
    rw [← hview] at hmc
    have hv : v.memo.val.length = v.tokens.val.length := hml
    have hpos : 0 < v.tokens.val.length := he.1
    step with parse_file_spec v.tokens source hroom MAX_DEPTH noSeeds v 0#usize he
      (fun _ _ _ h => by simp [noSeeds] at h) hgood hpos hv hmc hms as ⟨r, s', p1⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := p1
    step as ⟨cf1, hcf1⟩
    cases cf1 with
    | Continue val2 =>
      cases val2 with
      | none =>
        simp only []
        have hr : r = .Ok none := by simpa [unbranch] using hcf1
        rw [hr] at g5 g6 g7
        have hl2 : s'.memo.val.length = v.tokens.val.length := by rw [g2.1]; exact hv
        have hnm : ∀ o, FileAgrees source tokens (.Err (.InvalidSyntax o)) := by
          intro o
          simp only [Agrees] at g6
          obtain ⟨n₀, hn⟩ := g6
          exact ⟨n₀, fun n hn' => Or.inl (by rw [hfile]; exact hn n hn')⟩
        step with refusal_correct v.tokens source hroom s' he g1 hl2 g5 g7 hpos as ⟨r2, s2, q1, q2, q3, q4⟩
        step as ⟨cf2, hcf2⟩
        cases cf2 with
        | Continue val3 =>
          simp only [WP.spec_ok]
          have hr2 : r2 = .Ok val3 := by simpa [unbranch] using hcf2
          obtain ⟨o, rfl⟩ := q1 val3 hr2
          exact hnm o
        | Break e2 =>
          step as ⟨r3, r3_post⟩
          rcases e2 with x | e'
          · cases x
          · have hr2 : r2 = .Err e' := by simpa [unbranch] using hcf2
            have h3 : r3 = .Err e' := by simpa [resErr] using r3_post
            rw [h3]
            cases e' with
            | InvalidSyntax o => exact hnm o
            | TooDeep o =>
              show Spec.parseFile (specSrc source) (tokens.val.map specTok) (MAX_DEPTH.val / 2) = none
              exact hstat _ (q3 o hr2)
            | TooLarge => trivial
      | some hit =>
        simp only [WP.spec_ok]
        have hr : r = .Ok (some hit) := by simpa [unbranch] using hcf1
        rw [hr] at g3 g4 g6
        simp only [Agrees] at g6
        obtain ⟨vn, ⟨n₀, hn⟩, hm⟩ := g6
        obtain ⟨ns, hvn⟩ := file_matched_module _ _ n₀ vn hit.«end».val (hn n₀ le_rfl)
        subst hvn
        obtain ⟨ge1, ge2, ge3⟩ := g3
        obtain ⟨gf1, gf2, gf3⟩ := g4
        have hsafe : PatternSafe v := by
          rw [hveq]
          simp [PatternSafe, NoPatternsIfFalse]
        have hret : s'.tokens.val = sig.val := by rw [g1.1, hsig, hs]
        refine ⟨?_, g2.preserve hsafe, hret⟩
        refine ⟨ns, hit.«end».val, ⟨n₀, fun n hn' => ?_⟩, hm, ge3, gf1, ?_, ?_⟩
        · rw [hfile]; exact hn n hn'
        · rw [← hsigspec]
          simpa [specToks] using ge2
        · rw [← hsigspec]
          unfold specToks
          simp [List.getElem?_map, List.getElem?_eq_getElem gf2, specTok, gf3]
    | Break e1 =>
      step as ⟨r1, r1_post⟩
      rcases e1 with x | e'
      · cases x
      · have hr : r = .Err e' := by simpa [unbranch] using hcf1
        rw [hr] at g6
        have h1 : r1 = .Err e' := by simpa [resErr] using r1_post
        rw [h1]
        cases e' with
        | InvalidSyntax o =>
          simp only [Agrees] at g6
          obtain ⟨n₀, hn⟩ := g6
          exact ⟨n₀, fun n hn' => Or.inr (by rw [hfile]; exact hn n hn')⟩
        | TooDeep o =>
          simp only [Agrees] at g6
          show Spec.parseFile (specSrc source) (tokens.val.map specTok) (MAX_DEPTH.val / 2) = none
          rw [hfile]
          exact g6
        | TooLarge =>
          simp only [Agrees] at g6
          trivial
  | Break e =>
    step as ⟨r1, r1_post⟩
    rcases e with x | e'
    · cases x
    · have hr0 : r0 = .Err e' := by simpa [unbranch] using hcf
      rw [hr0] at h0
      rcases h0 with rfl | ⟨⟨o, rfl⟩, hend⟩
      · have h1 : r1 = .Err .TooLarge := by simpa [resErr] using r1_post
        rw [h1]
        trivial
      have h1 : r1 = .Err (.InvalidSyntax o) := by simpa [resErr] using r1_post
      rw [h1]
      refine ⟨0, fun n _ => Or.inl ?_⟩
      simp [Spec.parseFile, hend]

theorem parse_tracked_correct (source : Slice U8)
    (tokens : Slice token.Token) (h32 : U32.max < Usize.max)
    (hlen : tokens.length + 2 ≤ Usize.max) :
    parse_tracked source tokens ⦃ r => match r with
      | .Ok pair => FileAgrees source tokens (.Ok pair.1) ∧ NoPatternsIfFalse pair.1 pair.2
      | .Err e => FileAgrees source tokens (.Err e) ⦄ := by
  apply tracked_of_significant
  refine WP.spec_mono (significant_tokens_eq tokens) ?_
  intro sig hs
  refine WP.spec_mono (parse_significant_correct source tokens sig hs h32 hlen) ?_
  intro r h
  cases r with
  | Ok _ => exact ⟨h.1, h.2.1⟩
  | Err _ => exact h

theorem parse_file_correct (source : Slice U8)
    (tokens : Slice token.Token) (h32 : U32.max < Usize.max)
    (hlen : tokens.length + 2 ≤ Usize.max) :
    parse source tokens ⦃ r => FileAgrees source tokens r ⦄ := by
  refine parse_of_tracked source tokens (FileAgrees source tokens) ?_
  refine WP.spec_mono (parse_tracked_correct source tokens h32 hlen) ?_
  intro r h
  cases r with
  | Ok _ => exact h.1
  | Err _ => exact h

theorem parse_file_no_too_deep (source : Slice U8)
    (tokens : Slice token.Token) (h32 : U32.max < Usize.max)
    (hlen : tokens.length + 2 ≤ Usize.max)
    (hanswer : Spec.parseFile (specSrc source) (tokens.val.map specTok)
      (MAX_DEPTH.val / 2) ≠ none) :
    parse source tokens ⦃ r => ∀ o, r ≠ .Err (.TooDeep o) ⦄ :=
  WP.spec_mono (parse_file_correct source tokens h32 hlen) (fun r h o ho => by
    subst ho
    exact hanswer h)

end seedbed_python.parser
