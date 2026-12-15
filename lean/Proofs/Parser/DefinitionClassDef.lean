import Proofs.Parser.DefinitionClassAux
import Proofs.Parser.StarNamedExpressions
import Proofs.Parser.BranchSpec
open Aeneas Aeneas.Std Result

namespace seedbed_python.parser

def classRawBody : RuleFn := fun src s pos x =>
  definition.class_with_decorators src s pos x (alloc.vec.Vec.deref (alloc.vec.Vec.new tree.NodeId))

theorem parse_class_def_raw_eq : definition.parse_class_def_raw = viaDescend classRawBody := by
  funext src s pos x
  unfold definition.parse_class_def_raw viaDescend classRawBody
  rfl

theorem class_raw_alt (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (seeds : Seeds) (hr : Room toks) (pos x : Usize) (f : Nat) (hf : f ≤ x.val / 2)
    (hfit : SeedsFit .class_def_raw seeds pos.val) (he : EndsEof toks)
    (hp : pos.val < toks.val.length)
    (hL : ListSpec st toks src .type_params type_param.parse_type_params x)
    (hA : ArgsSpec st toks src .arguments expression.parse_arguments x)
    (hB : ListSpec st toks src .block compound.parse_block x) :
    AltSpecS st toks src seeds pos classRawBody x
      (fun n => cx st (specSrc src) (specToks toks) pos.val n classAlt) f
      (fun nodes t hit => ActQ st (specSrc src) (specToks toks) .class_def_raw pos.val nodes
        (.alt 0 t) hit) := by
  intro s hg hml hm hms
  unfold classRawBody
  refine WP.spec_mono (class_core st toks src seeds hr pos x f hf hfit he hp hL hA hB _ [] s hg hml hm
    hms (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.new] using MeansAll.nil _)) ?_
  rintro ⟨r, s'⟩ ⟨a1, a2, a3, a4, a5, a6⟩
  refine ⟨a1, a2, a3, a4, a5, agree_mono_q a6 ?_⟩
  intro t hit ⟨n, hn, hmn⟩
  refine ⟨n, hn, ?_⟩
  rw [(class_action_node st _ _ _ _ _ _ hn).1] at hmn
  exact hmn

theorem class_raw_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (hr : Room toks) (x : Usize)
    (hL : ListSpec st toks src .type_params type_param.parse_type_params x)
    (hA : ArgsSpec st toks src .arguments expression.parse_arguments x)
    (hB : ListSpec st toks src .block compound.parse_block x) :
    RawSpecS st toks src .class_def_raw classRawBody x := by
  intro seeds s pos he hfit hg hp hml hm hms
  refine raw_of_altS st toks src seeds .class_def_raw _ x pos s _ (fun n => ?_) hg hml hm hms
    (last_specS st toks src seeds pos x _ _ _ 0 _
      (class_raw_alt st toks src seeds hr pos x _ (by scalar_tac) hfit he hp hL hA hB))
  rw [chain_run st _ _ .class_def_raw pos.val [] classAlt (class_not_leftRec st)
    (class_body st) n]
  rfl

theorem parse_class_def_raw_step (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (b : Usize) (hr : Room toks)
    (hL : ∀ c, c.val + 1 = b.val →
      ListSpec st toks src .type_params type_param.parse_type_params c)
    (hA : ∀ c, c.val + 1 = b.val →
      ArgsSpec st toks src .arguments expression.parse_arguments c)
    (hB : ∀ c, c.val + 1 = b.val → ListSpec st toks src .block compound.parse_block c) :
    StmtSpec st toks src .class_def_raw definition.parse_class_def_raw b := by
  rw [parse_class_def_raw_eq]
  exact desc_stmt_step st toks src .class_def_raw classRawBody b
    (fun c hc => class_raw_raw_step st toks src hr c (hL c hc) (hA c hc) (hB c hc))

def cdAlt0 : Spec.Peg Spec.Rule := .seq [.ref .decorators, .ref .class_def_raw]

theorem class_def_body (st : Spec.Stubs) : (Spec.grammar st).body .class_def =
    .choice ([cdAlt0] ++ [passAlt .class_def_raw]) := rfl

theorem class_def_not_leftRec (st : Spec.Stubs) : (Spec.grammar st).leftRec .class_def = false := by
  simp [grammar_leftRec, Spec.Rule.isStub, Spec.Rule.written, Spec.Rule.leftRecursive]

theorem class_def_actions (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (p : Nat) :
    ∀ q v, (Spec.grammar st).action src toks .class_def p q (.alt 1 (.seq [.val (.node v)])) = .node v := by
  intro q v
  simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
    Spec.decoratedDefinitionAction, Spec.passOn]

def cdChain (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (pos n : Nat) :
    Option (Spec.Res Spec.Value) :=
  chainTo ([cdAlt0].map (cx st src toks pos n)) 0 (cx st src toks pos n (passAlt .class_def_raw))

theorem cdChain_eq (st : Spec.Stubs) (src : List Nat) (toks : List Spec.Tok) (pos n : Nat) :
    cdChain st src toks pos n = (cx st src toks pos n cdAlt0).bind
      (chooseNext 0 ((cx st src toks pos n (passAlt .class_def_raw)).bind (chooseNext 1 (some .fail)))) :=
  rfl

theorem class_decorated_agree (st : Spec.Stubs) (toks : alloc.vec.Vec token.Token) (src : Slice U8)
    (pos pos' : Usize) (f : Nat) (vs : List Spec.Node) (nodes : View)
    (hsd : SpecAns st (specSrc src) (specToks toks) .decorators pos.val (.matched (.nodes vs) pos'.val))
    (r : core.result.Result (Option (Hit tree.NodeId)) error.ParseError)
    (a6 : Agree (fun n => cx st (specSrc src) (specToks toks) pos'.val n classAlt) f
      (ClassQ st (specSrc src) (specToks toks) pos'.val vs nodes) nodes.Big r) :
    Agree (fun n => cdChain st (specSrc src) (specToks toks) pos.val n) f
      (ActQ st (specSrc src) (specToks toks) .class_def pos.val nodes) nodes.Big r := by
  have hAt := decorators_at st src toks pos.val _ _ hsd
  have hAtn : Spec.kindAt (specToks toks) pos.val ≠ some .KwClass := by rw [hAt]; simp
  have hf1 := class_raw_fail_at st (specSrc src) (specToks toks) pos.val hAtn
  have hevd := ev_run hsd
  have hpass : Eventually (fun n => (cx st (specSrc src) (specToks toks) pos.val n
      (passAlt .class_def_raw)).bind (chooseNext 1 (some .fail))) .fail :=
    eventually_bind (F := fun n => cx st (specSrc src) (specToks toks) pos.val n (passAlt .class_def_raw))
      (G := fun n a => chooseNext 1 (some .fail) a)
      (ev_ref_fail st _ _ .class_def_raw [] [] pos.val hf1) (eventually_const (fun _ => rfl))
  simp only [cdChain_eq]
  cases r with
  | Ok o =>
    cases o with
    | none =>
      refine agree_next (cx_mono st _ _ pos.val cdAlt0) ?_ hpass
      exact ev_ref_ok st _ _ .decorators _ _ pos.val pos'.val _ hevd
        (ev_ref_fail st _ _ .class_def_raw [] _ pos'.val (class_raw_ev_fail st _ _ pos'.val a6))
    | some hit =>
      obtain ⟨t, hev, n, hn, hmn⟩ := a6
      refine agree_first (i := 0) ?_ (by simp)
      refine ⟨.seq [.val (.nodes vs), .val (.node n)], ?_, decOf vs n, ?_, hmn⟩
      · exact ev_ref_ok st _ _ .decorators _ _ pos.val pos'.val _ hevd
          (ev_ref_ok st _ _ .class_def_raw [] _ pos'.val hit.«end».val _
            (class_raw_ev_ok st _ _ pos'.val hit.«end».val t n hev hn)
            (eventually_const (fun m => by simp [SQ_nil])))
      · simp [grammar_action, Spec.Rule.isStub, Spec.Rule.written, Spec.spineAction,
          Spec.decoratedDefinitionAction, (class_action_node st _ _ _ _ _ _ hn).2 vs]
  | Err e =>
    cases e with
    | InvalidSyntax o =>
      refine agree_first (i := 0) ?_ (by simp)
      exact ev_ref_ok st _ _ .decorators _ _ pos.val pos'.val _ hevd
        (ev_ref_error st _ _ .class_def_raw [] _ pos'.val (class_raw_ev_err st _ _ pos'.val a6))
    | TooDeep o =>
      refine agree_first (i := 0) ?_ (by simp)
      exact sq_ref_ok_none st _ _ .decorators [.ref .class_def_raw] [] pos.val pos'.val _ f hevd
        (ev_ref_none st _ _ .class_def_raw [] _ pos'.val f (class_raw_none st _ _ pos'.val f a6))
    | TooLarge =>
      exact agree_first (i := 0) a6 (by simp)

end seedbed_python.parser
