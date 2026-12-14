import Proofs.Parser.ImportAlias
import Proofs.Parser.ReturnStmt
import Proofs.Parser.PrimaryAlts
import Proofs.Parser.ImportDots
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

theorem kind_of_kindAt (toks : alloc.vec.Vec token.Token) (p : Nat) (k : token.TokenKind)
    (h : Spec.kindAt (specToks toks) p = some k) (hp : p < toks.val.length) : (toks.val[p]).kind = k := by
  simp [Spec.kindAt, specToks, hp, specTok] at h
  exact h

theorem alias_means (l : View) (id : tree.NodeId) (nm : text.TextRange) (asn : Option text.TextRange)
    (range : text.TextRange) (hid : id.val = l.nodes.length) :
    Means (l.push ⟨.Alias ⟨nm, asn⟩, range⟩) id
      (.importAlias (specSpan nm) (asn.map specSpan) (specSpan range)) := by
  refine ⟨1, ?_⟩
  rw [meaning]
  simp only [View.push, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]

def asPeg : Spec.Peg Spec.Rule := .opt (.seq [.tok .KwAs, .tok .Name])

section
variable (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok)

theorem sq_as_yes (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat)
    (h1 : Spec.kindAt toks q = some .KwAs) (h2 : Spec.kindAt toks (q + 1) = some .Name) :
    SQ st src toks n [asPeg] acc q =
      some (.ok (.seq (acc ++ [.opt (some (.seq [.tok q, .tok (q + 1)]))])) (q + 2)) := by
  simp [SQ, asPeg, Spec.execSeq, Spec.exec, Spec.optRes, Spec.Peg.isCut, h1, h2]

theorem sq_as_no (n : Nat) (acc : List (Spec.PTree Spec.Value)) (q : Nat)
    (h : ¬ (Spec.kindAt toks q = some .KwAs ∧ Spec.kindAt toks (q + 1) = some .Name)) :
    SQ st src toks n [asPeg] acc q = some (.ok (.seq (acc ++ [.opt none])) q) := by
  by_cases h1 : Spec.kindAt toks q = some .KwAs
  · have h2 : Spec.kindAt toks (q + 1) ≠ some .Name := fun h2 => h ⟨h1, h2⟩
    simp [SQ, asPeg, Spec.execSeq, Spec.exec, Spec.optRes, Spec.Peg.isCut, h1, h2]
  · simp [SQ, asPeg, Spec.execSeq, Spec.exec, Spec.optRes, Spec.Peg.isCut, h1]

end

def asAlt : Spec.Peg Spec.Rule := .seq [.tok .Name, asPeg]

def importAsNameBody : RuleFn := fun _ state pos _ => do
  let b ← parser.«at» state pos token.TokenKind.Name
  if b
  then
    let i ← pos + 1#usize
    let nm ← parser.action.node_range state pos i
    parser.import.alias_after state nm pos i
  else
    let r1 ← parser.no_match tree.NodeId
    ok (r1, state)

theorem parse_import_from_as_name_eq : import.parse_import_from_as_name = viaDescend importAsNameBody := by
  funext src s pos x
  unfold import.parse_import_from_as_name viaDescend importAsNameBody
  rfl

theorem import_from_as_name_body (st : Spec.Stubs) : (Spec.grammar st).body .import_from_as_name =
    .choice ([] ++ [asAlt]) := rfl

theorem import_from_as_name_not_leftRec (st : Spec.Stubs) :
    (Spec.grammar st).leftRec .import_from_as_name = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem import_from_as_name_actions (st : Spec.Stubs) (toks : List Spec.Tok) (p q i j k : Nat) :
    (Spec.grammar st).action src toks .import_from_as_name p q (.alt 0 (.seq [.tok i, .opt none])) =
      .node (.importAlias (Spec.tokSpan toks i) none (Spec.extra toks p q)) ∧
    (Spec.grammar st).action src toks .import_from_as_name p q
      (.alt 0 (.seq [.tok i, .opt (some (.seq [.tok j, .tok k]))])) =
      .node (.importAlias (Spec.tokSpan toks i) (some (Spec.tokSpan toks k)) (Spec.extra toks p q)) := by
  constructor <;>
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.importFromAsNameAction, Spec.asnameOf]

theorem cx_as_alt_no (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat)
    (h : Spec.kindAt toks p ≠ some .Name) : cx st src toks p n asAlt = some .fail := by
  simp [cx, asAlt, Spec.exec, Spec.execSeq, h, Spec.Peg.isCut]

theorem cx_as_alt (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p n : Nat)
    (h : Spec.kindAt toks p = some .Name) :
    cx st src toks p n asAlt = SQ st src toks n [asPeg] [.tok p] (p + 1) := by
  simp only [cx, asAlt, Spec.exec, Spec.execSeq, h, ↓reduceIte, Option.bind_some, Spec.Peg.isCut]
  rfl

theorem import_from_as_name_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (pos y : Usize) (f : Nat) (he : EndsEof toks) (hr : Room toks) :
    AltSpec st toks src seeds pos importAsNameBody y
      (fun n => cx st (specSrc src) (specToks toks) pos.val n asAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .import_from_as_name pos.val nodes (.alt 0 t) hit) := by
  intro s hg hml hm hms
  have ht := hg.1
  unfold importAsNameBody
  step with at_kind_spec s pos .Name (fun k' => by cases k' <;> simp [token.TokenKind.read_discriminant])
    as ⟨bb, hbb⟩
  split
  · rename_i hb
    obtain ⟨hlt, hkk⟩ := hbb.mp hb
    have hk' := kindAt_of_at toks s pos.val .Name ht hlt hkk
    have hlt' : pos.val < toks.val.length := by rw [← ht]; exact hlt
    step as ⟨i, hi⟩
    step with node_range_exact s pos i hlt (by scalar_tac) as ⟨nm, hnm⟩
    step with alias_after_spec toks s nm pos i hg hr (by scalar_tac) (by scalar_tac)
      as ⟨r3, s3, hpost⟩
    obtain ⟨f1, f2, f3, f4⟩ := hpost
    have hkn : (toks.val[pos.val]'hlt').kind = .Name := by subst ht; exact hkk
    have hnmv : specSpan nm = Spec.tokSpan (specToks toks) pos.val := by
      rw [hnm, tokspan_eq toks pos.val hlt']
      simp only [specSpan, ht]
    rcases f4 with ⟨rfl, hlen⟩ | ⟨id, rfl, hid, h1, h2, hn, hno⟩ | ⟨id, e, rfl, he2, hid, hk1, hk2, h3, h1, h2, hn⟩
    · exact ⟨f1, f2, trivial, trivial, trivial, hlen⟩
    · have hi' : i.val = pos.val + 1 := by scalar_tac
      have hs2 : Spec.isLayoutKind (toks.val[i.val - 1]).kind = false := by
        simp only [hi', Nat.add_sub_cancel, hkn, Spec.isLayoutKind]
      have hs0 : 0 < i.val := by scalar_tac
      refine ⟨f1, f2, ⟨by scalar_tac, by scalar_tac, by rw [viewOf_nodes hn]; simp [hid]⟩,
        ⟨hs0, h2, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow hm f2.2, by rw [f3]; exact hms⟩,
        .seq [.tok pos.val, .opt none], ?_,
        ⟨.importAlias (Spec.tokSpan (specToks toks) pos.val) none
          (Spec.extra (specToks toks) pos.val i.val),
          (import_from_as_name_actions st _ _ _ _ 0 0).1, ?_⟩⟩
      · refine eventually_const (fun n => ?_)
        rw [cx_as_alt st _ _ _ n hk', sq_as_no st _ _ n _ _ (by rw [hi'] at hno; exact hno), hi']
        simp
      · rw [extra_range toks pos.val i.val hlt' h2 hs0 hs2, hn, ← hnmv]
        exact alias_means (viewOf s) _ nm none _ hid
    · have hi' : i.val = pos.val + 1 := by scalar_tac
      have hs0 : 0 < e.val := by scalar_tac
      have hkn2 : (toks.val[i.val + 1]'h3).kind = .Name := kind_of_kindAt toks _ _ hk2 h3
      have hs2 : Spec.isLayoutKind (toks.val[e.val - 1]).kind = false := by
        have e1 : e.val - 1 = i.val + 1 := by scalar_tac
        simp only [e1, hkn2, Spec.isLayoutKind]
      refine ⟨f1, f2, ⟨by scalar_tac, by scalar_tac, by rw [viewOf_nodes hn]; simp [hid]⟩,
        ⟨hs0, h2, hs2⟩, ⟨by rw [f3]; exact MemoCorrect.grow hm f2.2, by rw [f3]; exact hms⟩,
        .seq [.tok pos.val, .opt (some (.seq [.tok (pos.val + 1), .tok (pos.val + 1 + 1)]))], ?_,
        ⟨.importAlias (Spec.tokSpan (specToks toks) pos.val)
          (some (Spec.tokSpan (specToks toks) (pos.val + 1 + 1)))
          (Spec.extra (specToks toks) pos.val e.val),
          (import_from_as_name_actions st _ _ _ _ (pos.val + 1) (pos.val + 1 + 1)).2, ?_⟩⟩
      · refine eventually_const (fun n => ?_)
        have hk1' : Spec.kindAt (specToks toks) (pos.val + 1) = some .KwAs := by rw [← hi']; exact hk1
        have hk2' : Spec.kindAt (specToks toks) (pos.val + 1 + 1) = some .Name := by
          rw [← hi']; exact hk2
        rw [cx_as_alt st _ _ _ n hk', sq_as_yes st _ _ n _ _ hk1' hk2']
        have he3 : e.val = pos.val + 1 + 2 := by scalar_tac
        rw [he3]
        simp
      · have hid3 : pos.val + 1 + 1 = i.val + 1 := by rw [hi']
        rw [extra_range toks pos.val e.val h1 h2 hs0 hs2, hn, hid3, tokspan_eq toks (i.val + 1) h3,
          ← hnmv]
        exact alias_means (viewOf s) _ nm (some _) _ hid
  · rename_i hb
    step*
    obtain rfl := ‹_ = core.result.Result.Ok (none : Option (Hit tree.NodeId))›
    exact ⟨hg, Grow.refl _, trivial, trivial, ⟨hm, hms⟩, eventually_const (fun n => by
      rw [cx_as_alt_no st _ _ _ n (kindAt_of_not_at toks s pos.val .Name ht (fun h => hb (hbb.mpr h)))])⟩

theorem import_from_as_name_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize) : RawSpec st toks src .import_from_as_name importAsNameBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_alt st toks src seeds .import_from_as_name _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_spec st toks src seeds pos x _ _ _ 0 _ (import_from_as_name_alt st toks src seeds pos x _ he hr))
  rw [chain_run st _ _ .import_from_as_name pos.val [] asAlt
    (import_from_as_name_not_leftRec st) (import_from_as_name_body st) n]
  rfl

theorem parse_import_from_as_name_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks) :
    RuleSpec st toks src .import_from_as_name import.parse_import_from_as_name b := by
  rw [parse_import_from_as_name_eq]
  exact desc_rule_step st toks src .import_from_as_name importAsNameBody b
    (fun c _ => import_from_as_name_raw_step st toks src hr c)

end seedbed_python.parser
