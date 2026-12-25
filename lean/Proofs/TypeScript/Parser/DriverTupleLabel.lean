import Proofs.TypeScript.Parser.DriverScan
import Proofs.TypeScript.Parser.FullRecord
import Proofs.TypeScript.Parser.NameRole
import Proofs.TypeScript.Parser.TokenEq
import Spec.TypeScript.Full.NamedTupleRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.tuple_label

open Spec.TypeScript

def Label.decode (l : Label) : Full.TupleLabel :=
  ⟨l.dots.map specToken, specToken l.name, l.question.map specToken, specToken l.colon⟩

def firstPos (dots : Option token.Token) (labelToken : token.Token) : Usize :=
  match dots with | some t => t.span.start | none => labelToken.span.start

def Bounds (src : Source) (t : token.Token) : Prop :=
  t.span.start.val ≤ t.span.stop.val ∧ t.span.stop.val ≤ src.length

def Label.Valid (src : Source) (l : Label) : Prop :=
  (∀ t, l.dots = some t → Bounds src t) ∧ Bounds src l.name ∧
  (∀ t, l.question = some t → Bounds src t) ∧
  (firstPos l.dots l.name).val ≤ l.colon.span.stop.val ∧ l.colon.span.stop.val ≤ src.length

def LabelResult (src : Source) (r : core.result.Result Label error.ParseError)
    (answer : Except Initial.Failure Full.TupleLabel) : Prop :=
  match r with
  | .Err .Miss => answer = .error .miss
  | .Err (.Lexical e) => answer = .error (.lexical (specLexError e))
  | .Err .Exhausted => answer = .error .exhausted
  | .Err (.SyntaxError _) | .Err .TooLarge => False
  | .Ok l => answer = .ok l.decode ∧ l.Valid src

variable {src : reader.Input} {mode : token.Mode} {ctx : Initial.Context}
  {dots : Option token.Token} {labelToken : token.Token}

private theorem colon_spec [src.Fresh] (hm : ctx.mode = specMode mode) (mark : token.Token)
    (hd : ∀ t, dots = some t → Bounds src.spec t)
    (hn : Bounds src.spec labelToken) (hq : Bounds src.spec mark)
    (lo : (firstPos dots labelToken).val ≤ mark.span.stop.val) :
    colon src mode dots labelToken mark ⦃ r => LabelResult src.spec r
      (Full.tupleColon src.spec ctx (dots.map specToken) (specToken labelToken) (specToken mark)) ⦄ := by
  rw [colon, Full.tupleColon]
  apply WP.spec_bind (reader.scan_doc_spec src mark.span.stop .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [show (specToken mark).span.stop = mark.span.stop.val by rfl, ← hs]
  cases item with
  | Err => rw [WP.spec_ok]; rfl
  | Ok x =>
    have bounds := (reader.scan_valid hs.symm).1.1.bounds
    simp only [specScan, kind_ne, Std.bind_ok, show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Colon = .colon by rfl]
    by_cases c : specTokenKind x.kind = .colon
    · simp only [ite_eq_left c, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨rfl, hd, hn, fun t eq => by cases eq; exact hq, lo.trans bounds.1, bounds.2⟩
    · simp only [ite_eq_right c, ↓reduceIte, WP.spec_ok]
      rfl

private theorem question_spec [src.Fresh] (hm : ctx.mode = specMode mode)
    (hd : ∀ t, dots = some t → Bounds src.spec t)
    (hn : Bounds src.spec labelToken) (lo : (firstPos dots labelToken).val ≤ labelToken.span.stop.val) :
    question src mode dots labelToken ⦃ r => LabelResult src.spec r
      (Full.tupleQuestion src.spec ctx (dots.map specToken) (specToken labelToken)) ⦄ := by
  rw [question, Full.tupleQuestion]
  apply WP.spec_bind (reader.scan_doc_spec src labelToken.span.stop .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [show (specToken labelToken).span.stop = labelToken.span.stop.val by rfl, ← hs]
  cases item with
  | Err => rw [WP.spec_ok]; rfl
  | Ok x =>
    have bounds := (reader.scan_valid hs.symm).1.1.bounds
    simp only [specScan, kind_eq, kind_ne, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Question = .question by rfl, show specTokenKind .Colon = .colon by rfl]
    by_cases q : specTokenKind x.kind = .question
    · simp only [ite_eq_left q]
      exact colon_spec hm x hd hn (reader.scanned_bounds hs.symm) (lo.trans bounds.1)
    simp only [ite_eq_right q]
    by_cases c : specTokenKind x.kind = .colon
    · simp only [ite_eq_left c, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨rfl, hd, hn, (fun _ eq => by cases eq), lo.trans bounds.1, bounds.2⟩
    · simp only [ite_eq_right c, ↓reduceIte, WP.spec_ok]
      rfl

private theorem label_at_spec [src.Fresh] (hm : ctx.mode = specMode mode) (pos : Usize)
    (hs : Initial.Doc.Reader.scan ⟨ctx.mode, src.spec.entry⟩ src.spec.bytes pos.val .normal = .ok (specToken labelToken))
    (hd : ∀ t, dots = some t → Bounds src.spec t ∧ t.span.start.val ≤ pos.val) :
    label_at src mode dots labelToken ⦃ r => LabelResult src.spec r
      (Full.tupleLabelAt src.spec ctx pos.val (dots.map specToken)) ⦄ := by
  rw [label_at, Full.tupleLabelAt, hs]
  step with name_role.NameRole.accepts_spec .Property labelToken.kind as ⟨allow, ha⟩
  change allow = Initial.NameRole.property.accepts (specToken labelToken).kind at ha
  simp only [← ha]
  cases allow
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; rfl
  · simp only [↓reduceIte]
    have hn := reader.scanned_bounds (x := labelToken) hs
    apply question_spec hm (fun t eq => (hd t eq).1) hn
    cases dots with
    | none => exact hn.1
    | some t => exact (hd t rfl).2.trans (reader.scan_valid hs).1.1.bounds.1

theorem read_spec (src : reader.Input) [src.Fresh] (mode : token.Mode) (ctx : Initial.Context) (pos : Usize)
    (active : Bool) (hm : ctx.mode = specMode mode) :
    read src mode pos active ⦃ r => LabelResult src.spec r
      (Full.readTupleLabel src.spec ctx pos.val active) ⦄ := by
  rw [read, Full.readTupleLabel]
  apply WP.spec_bind (reader.scan_doc_spec src pos .Normal mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err => rw [WP.spec_ok]; rfl
  | Ok x =>
    cases active
    · simp only [specScan, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; rfl
    simp only [specScan, ↓reduceIte,
      kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Ellipsis = .ellipsis by rfl]
    by_cases dots : specTokenKind x.kind = .ellipsis
    case neg =>
      simp only [ite_eq_right dots]
      exact label_at_spec (dots := none) hm pos hs.symm (by intros; contradiction)
    simp only [ite_eq_left dots]
    apply WP.spec_bind (reader.scan_doc_spec src x.span.stop .Normal mode)
    intro labelToken scan
    simp only [specGoal, ← hm] at scan
    cases labelToken with
    | Err =>
      rw [WP.spec_ok, Full.tupleLabelAt, show (specToken x).span.stop = x.span.stop.val by rfl,
        ← scan]
      rfl
    | Ok n =>
      apply label_at_spec (dots := some x) hm x.span.stop scan.symm
      intro t eq
      cases eq
      have hb := reader.scanned_bounds (x := x) hs.symm
      exact ⟨hb, hb.1⟩

end seedbed_typescript.parser.driver.tuple_label
