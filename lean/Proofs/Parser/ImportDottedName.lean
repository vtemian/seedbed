import Proofs.Parser.ImportDottedValue
import Proofs.Parser.PrimaryStep
import Proofs.Parser.TPrimary
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem node_range_range (toks : alloc.vec.Vec token.Token) (s : Parser) (pos e : Usize)
    (hg : Good toks s) (hlt : pos.val < e.val) (he : e.val ≤ toks.val.length) :
    action.node_range s pos e ⦃ v => ∃ h1 : pos.val < toks.val.length, ∃ h2 : e.val - 1 < toks.val.length,
      v = ⟨(toks.val[pos.val]).range.start, (toks.val[e.val - 1]).range.«end»⟩ ⦄ := by
  have ht := hg.1
  have hpl : pos.val < s.tokens.val.length := by rw [ht]; scalar_tac
  unfold action.node_range
  step with start_offset_exact s pos hpl as ⟨a, ha⟩
  step with end_offset_range s pos e hlt (by rw [ht]; exact he) as ⟨c, hc1, hc⟩
  subst ht
  exact ⟨hpl, hc1, by rw [ha, hc]⟩

theorem dotted_name_node_spec (toks : alloc.vec.Vec token.Token) (s : Parser) (pos e : Usize)
    (hg : Good toks s) (hr : Room toks) (hlt : pos.val < e.val) (he : e.val ≤ toks.val.length) :
    import.dotted_name_node s pos e ⦃ r s' => Good toks s' ∧ Grow s s' ∧ s'.memo = s.memo ∧
      ((r = .Err .TooLarge ∧ (viewOf s').Big) ∨ ∃ id, r = .Ok (some ⟨id, e⟩) ∧
        id.val = s.arena.nodes.val.length ∧ ∃ h1 : pos.val < toks.val.length,
        ∃ h2 : e.val - 1 < toks.val.length,
        viewOf s' = (viewOf s).push ⟨.Expr (.Name ⟨(toks.val[pos.val]).range.start,
          (toks.val[e.val - 1]).range.«end»⟩ .Load), ⟨(toks.val[pos.val]).range.start,
          (toks.val[e.val - 1]).range.«end»⟩⟩) ⦄ := by
  unfold import.dotted_name_node
  step with node_range_range toks s pos e hg hlt he as ⟨id, h1, h2, hid⟩
  subst hid
  step with finish_range toks s (.Expr (.Name ⟨(toks.val[pos.val]).range.start,
    (toks.val[e.val - 1]).range.«end»⟩ .Load)) pos e hg hr hlt he as ⟨r, s', f1, f2, f3, f4⟩
  exact ⟨f1, f2, f3, f4⟩

theorem dotted_name_means (l : View) (id : tree.NodeId) (range : text.TextRange)
    (hid : id.val = l.nodes.length) :
    Means (l.push ⟨.Expr (.Name range .Load), range⟩) id (.name .Load (specSpan range)) :=
  name_means l id range .Load hid

def dottedTail : Hit tree.NodeId → RuleFn := fun left src state1 pos x => do
  let b ← parser.«at» state1 left.«end» token.TokenKind.Dot
  if b
  then
    let i ← left.«end» + 1#usize
    let b1 ← parser.«at» state1 i token.TokenKind.Name
    if b1
    then
      let i1 ← left.«end» + 2#usize
      import.dotted_name_node state1 pos i1
    else
      let r1 ← parser.no_match tree.NodeId
      ok (r1, state1)
  else
    let r1 ← parser.no_match tree.NodeId
    ok (r1, state1)

def dottedFirst : RuleFn := fun _ state pos _ => import.dotted_name_first state pos

theorem parse_dotted_name_eq : import.parse_dotted_name = parseLR .DottedName := by
  funext src s pos x
  unfold import.parse_dotted_name parseLR
  rfl

theorem dotted_name_extend_eq : import.dotted_name_extend = seedThen .DottedName dottedTail := by
  funext src s pos x
  unfold import.dotted_name_extend seedThen dottedTail
  rw [parse_dotted_name_eq]
  rfl

theorem dotted_name_raw_eq : import.dotted_name_raw = orElse (seedThen .DottedName dottedTail) dottedFirst := by
  funext src s pos x
  unfold import.dotted_name_raw orElse dottedFirst
  rw [dotted_name_extend_eq]
  rfl

theorem dotted_name_dispatch_eq (src : Slice U8) (s : Parser) (pos x : Usize) :
    memo_dispatch src s pos x .DottedName = import.dotted_name_raw src s pos x := by
  unfold memo_dispatch
  rfl

theorem action_dotted_0 (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q k i : Nat) (a : Spec.Node) :
    (Spec.grammar st).action src toks .dotted_name p q (.alt 0 (.seq [.val (.node a), .tok k, .tok i])) =
      .node (.name .Load (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.dottedNameAction]

theorem action_dotted_1 (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p q i : Nat) :
    (Spec.grammar st).action src toks .dotted_name p q (.alt 1 (.seq [.tok i])) =
      .node (.name .Load (Spec.extra toks p q)) := by
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction, Spec.dottedNameAction]

theorem dotted_tail_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hr : Room toks) :
    TailSpec st toks src seeds pos x [.tok .Dot, .tok .Name] dottedTail f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .dotted_name pos.val nodes (.alt 0 t) hit) := by
  intro _ s left lv hg hml hm hms hmv hpq hqle hqlt hn0 hsol
  have ht := hg.1
  unfold dottedTail
  step with at_kind_spec s left.«end» .Dot
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s left.«end».val .Dot ht hlt hk
    step as ⟨i, hi⟩
    step with at_kind_spec s i .Name
      (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb2, hbb2⟩
    split
    · rename_i hb2
      obtain ⟨hlt2, hk2⟩ := hbb2.mp hb2
      have hk2' := kindAt_of_at toks s i.val .Name ht hlt2 hk2
      step as ⟨i1, hi1⟩
      have hlt' : pos.val < i1.val := by scalar_tac
      have hlt2' : i.val < toks.val.length := by rw [← ht]; exact hlt2
      have hle : i1.val ≤ toks.val.length := by scalar_tac
      step with dotted_name_node_spec toks s pos i1 hg hr hlt' hle as ⟨r3, s3, f1, f2, f3, f4⟩
      rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, h1, h2, hn⟩
      · exact ⟨f1, f2, trivial, trivial, trivial, hlen⟩
      · have hi1' : i1.val - 1 = i.val := by scalar_tac
        have hkn : (toks.val[i.val]'(by rw [← ht]; exact hlt2)).kind = .Name := by
          simp only [← ht]; exact hk2
        have hs2 : Spec.isLayoutKind (toks.val[i1.val - 1]).kind = false := by
          simp only [hi1']
          rw [hkn]
          rfl
        have hiq : i.val = left.«end».val + 1 := by scalar_tac
        have h1q : i1.val = left.«end».val + 1 + 1 := by scalar_tac
        have hF : ∀ n, SQ st (specSrc src) (specToks toks) n [.tok .Dot, .tok .Name] [.val (.node lv)]
            left.«end».val = some (.ok (.seq [.val (.node lv), .tok left.«end».val,
              .tok (left.«end».val + 1)]) i1.val) := by
          intro n
          rw [hiq] at hk2'
          simp only [SQ_tok, hk', hk2', ↓reduceIte, SQ_nil, h1q, List.cons_append, List.nil_append]
        refine ⟨f1, f2, ⟨by scalar_tac, hle, by rw [viewOf_nodes hn]; simp [hid]⟩,
          ⟨by scalar_tac, h2, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow hm f2.2, by rw [f3]; exact hms⟩,
          .seq [.val (.node lv), .tok left.«end».val, .tok (left.«end».val + 1)],
          eventually_const hF,
          ⟨.name .Load (Spec.extra (specToks toks) pos.val i1.val), action_dotted_0 st _ _ _ _ _ _ _, ?_⟩⟩
        rw [extra_range toks pos.val i1.val h1 h2 (by scalar_tac) hs2, hn]
        exact dotted_name_means (viewOf s) _ _ hid
    · rename_i hb2
      step*
      obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
      have hn2 : Spec.kindAt (specToks toks) (left.«end».val + 1) ≠ some .Name := by
        rw [← hi]
        exact kindAt_of_not_at toks s _ _ ht (fun h => hb2 (hbb2.mpr h))
      exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
        simp only [SQ_tok, hk', hn2, ↓reduceIte])⟩
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    have hn1 : Spec.kindAt (specToks toks) left.«end».val ≠ some .Dot :=
      kindAt_of_not_at toks s _ _ ht (fun h => hb (hbb.mpr h))
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      simp only [SQ_tok, hn1, ↓reduceIte])⟩

theorem dotted_first_spec (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (f : Nat) (hr : Room toks)
    (F : Nat → Option (Spec.Res Spec.Value))
    (hF : ∀ n, F n = some (if Spec.kindAt (specToks toks) pos.val = some .Name
      then .ok (.seq [.tok pos.val]) (pos.val + 1) else .fail)) :
    AltSpec st toks src seeds pos dottedFirst x F f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .dotted_name pos.val nodes (.alt 1 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold dottedFirst import.dotted_name_first
  step with at_kind_spec s pos .Name
    (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant]) as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Name ht hlt hk
    step as ⟨i1, hi1⟩
    have hlt' : pos.val < i1.val := by scalar_tac
    have hpl : pos.val < toks.val.length := by rw [← ht]; exact hlt
    have hle : i1.val ≤ toks.val.length := by scalar_tac
    step with dotted_name_node_spec toks s pos i1 hg hr hlt' hle as ⟨r3, s3, f1, f2, f3, f4⟩
    rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, h1, h2, hn⟩
    · exact ⟨f1, f2, trivial, trivial, trivial, hlen⟩
    · have hkn : (toks.val[pos.val]'h1).kind = .Name := by
        simp only [← ht]; exact hk
      have hs2 : Spec.isLayoutKind (toks.val[i1.val - 1]).kind = false := by
        have : i1.val - 1 = pos.val := by scalar_tac
        simp only [this]
        rw [hkn]
        rfl
      refine ⟨f1, f2, ⟨by scalar_tac, hle, by rw [viewOf_nodes hn]; simp [hid]⟩,
        ⟨by scalar_tac, h2, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow hm f2.2, by rw [f3]; exact hms⟩,
        .seq [.tok pos.val], eventually_const (fun n => by rw [hF n]; simp [hk', hi1]),
        ⟨.name .Load (Spec.extra (specToks toks) pos.val i1.val), action_dotted_1 st _ _ _ _ _, ?_⟩⟩
      rw [extra_range toks pos.val i1.val h1 h2 (by scalar_tac) hs2, hn]
      exact dotted_name_means (viewOf s) _ _ hid
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    have hn1 : Spec.kindAt (specToks toks) pos.val ≠ some .Name :=
      kindAt_of_not_at toks s _ _ ht (fun h => hb (hbb.mpr h))
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      rw [hF n]; simp [hn1])⟩

theorem dotted_dispatch (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos x : Usize) (he : EndsEof toks)
    (hfit : SeedsFit (specRule .DottedName) seeds pos.val) (hp : pos.val < toks.val.length)
    (hr : Room toks) : DispatchSpecW st toks src seeds .DottedName pos x := by
  intro s b hz hlt hg hml hm hms
  rw [dotted_name_dispatch_eq, dotted_name_raw_eq]
  by_cases hx : x.val = 0
  · obtain rfl := hz hx
    refine WP.spec_mono (orElse_zero _ _ src s pos x (seedThen_zero .DottedName dottedTail src s pos x hx)) ?_
    rintro ⟨r, s1⟩ ⟨h1, o, h2⟩
    subst h1 h2
    exact ⟨hg, Grow.refl _, trivial, trivial, trivial, Or.inl hx, fun _ => ⟨o, rfl⟩⟩
  · have hx' : 0 < x.val := by scalar_tac
    have A0 := seed_then_spec st toks src seeds b pos x .DottedName [.tok .Dot, .tok .Name] dottedTail
      (x.val / 2) (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .dotted_name pos.val nodes (.alt 0 t) hit)
      he hx' hlt hp hfit (dotted_tail_spec st toks src _ pos x (x.val / 2) hr)
    have A1 := dotted_first_spec st toks src (addSeed seeds .DottedName pos.val b) pos x (x.val / 2) hr
      (fun n => bx st (specSrc src) (specToks toks) (specRule .DottedName) pos.val b n (.seq [.tok .Name]))
      (fun n => by
        by_cases hk : Spec.kindAt (specToks toks) pos.val = some .Name <;>
          simp [bx, Spec.exec, Spec.execSeq, hk])
    have hmono : ∀ e, Mono (fun n => bx st (specSrc src) (specToks toks) (specRule .DottedName) pos.val b n e) :=
      fun e => bx_mono st _ _ _ _ _ e
    have C1 := last_spec st toks src (addSeed seeds .DottedName pos.val b) pos x dottedFirst _ (x.val / 2) 1
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .dotted_name pos.val nodes t hit) A1
    have C := orElse_spec st toks src (addSeed seeds .DottedName pos.val b) pos x (seedThen .DottedName dottedTail)
      _ _ _ (x.val / 2) 0
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .dotted_name pos.val nodes t hit) (hmono _) A0 C1
    refine WP.spec_mono (C s hg hml hm hms) ?_
    rintro ⟨r, s1⟩ ⟨a1, a2, a3, a4, a5, a6⟩
    refine ⟨a1, a2, a3, a4, a5, RoundAgreesW.of_agrees (round_of_agree (fun n => round_chain_gen st _ _ _ _ b
      [.seq [.ref .dotted_name, .tok .Dot, .tok .Name]] (.seq [.tok .Name]) rfl n) a6),
      fun h => absurd h hx⟩

theorem parse_dotted_name_step (st : Spec.Stubs)
    (toks : alloc.vec.Vec token.Token) (src : Slice U8) (b : Usize) (hr : Room toks) :
    RuleSpec st toks src .dotted_name import.parse_dotted_name b := by
  rw [parse_dotted_name_eq]
  exact lr_stepW .DottedName st toks src b (by simp [specRule, Spec.Rule.leftRecursive])
    (by simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, specRule, Spec.Rule.leftRecursive])
    (fun seeds pos x he hfit hp hx => dotted_dispatch st toks src seeds pos x he hfit hp hr)

end seedbed_python.parser
