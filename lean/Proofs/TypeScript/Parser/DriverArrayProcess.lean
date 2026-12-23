import Proofs.TypeScript.Parser.DriverArrayAppend
import Proofs.TypeScript.Parser.DriverArrayOmitted
import Spec.TypeScript.Full.ArrayItemsRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.array_binding

open Spec.TypeScript
open list (Head)

def Processed (owner : Owner) (src : Source) (s : full.Parser) (head : Head)
    (items : Initial.Items Full.Node)
    (answer : Initial.Reply Full.ArrayPart) (step : Step) (out : full.Parser) : Prop :=
  full.Extends s out ∧
  ((∃ e, step = .Done (.Err (.Parse e)) ∧ e ≠ .Miss ∧ full.FailurePost s out e answer) ∨
    ∃ next : Head, ∃ value flag stop tr, answer = .hit (value, flag) stop tr ∧
      step = owner.request next ∧
      next.saved = head.saved ∧ next.start = head.start ∧ next.depth = head.depth ∧
      next.context = head.context ∧
      next.Valid src out (Full.pushArray items value stop (flag.getD true)) ∧
      out.log.tokens.map specToken = s.log.tokens.map specToken ++ tr.tokens)

variable {src : Slice U8} {s t : full.Parser} {head : Head} {items : Initial.Items Full.Node}
  {value : Full.Node} {p : full.Parsed} {first : Initial.Derivation} {mode : Mode}

private theorem append_entry (owner : Owner) {stop : Usize} {flag : Option Bool}
    (ext : full.Extends s t) (valid : head.Valid (specSource src) t items)
    (means : full.Means (specSource src) t p.id value)
    (lt : head.items.span.stop.val < stop.val) (hi : stop.val ≤ (specSource src).length)
    (tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    append head p stop (flag.getD true) owner ⦃ next =>
      Processed owner (specSource src) s head items (.hit (value, flag) stop.val first) next t ⦄ := by
  apply WP.spec_mono (append_spec src t head p stop (flag.getD true) owner valid means lt hi)
  rintro next ⟨after, call, saved, start, depth, context, ok⟩
  exact ⟨ext, Or.inr ⟨after, _, _, _, _, rfl, call, saved, start, depth, context, ok, tokens⟩⟩

private theorem separator_spec (owner : Owner) {endAt : Usize}
    (ext : full.Extends s t) (valid : head.Valid (specSource src) t items)
    (hm : mode = specMode t.mode)
    (means : full.Means (specSource src) t p.id value)
    (ordinary : value.kind ≠ .omittedExpression)
    (lt : head.items.span.stop.val < endAt.val)
    (hi : endAt.val ≤ (specSource src).length)
    (tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    separator src t head ⟨p, endAt⟩ owner ⦃ next out => Processed owner (specSource src) s head items
      (Full.arrayEntryReply (specSource src) mode (.hit value endAt.val first)) next out ⦄ := by
  unfold separator
  rw [Full.arrayEntryReply, ite_eq_right ordinary]
  apply WP.spec_bind (scanner.scan_correct src endAt .Normal t.mode)
  intro item hs
  simp only [specGoal, ← hm] at hs
  rw [← hs]
  cases item with
  | Err e =>
    simp only [failed, Std.bind_ok, WP.spec_ok]
    exact ⟨ext, Or.inl ⟨.Lexical e, rfl, (fun bad => nomatch bad), rfl⟩⟩
  | Ok x =>
    simp only [specScan, kind_eq, Std.bind_ok, decide_eq_true_eq,
      show (specToken x).kind = specTokenKind x.kind by rfl,
      show specTokenKind .Comma = .comma by rfl,
      show specTokenKind .RightBracket = .rightBracket by rfl]
    by_cases hc : specTokenKind x.kind = .comma
    case neg =>
      simp only [ite_eq_right hc]
      by_cases hr : specTokenKind x.kind = .rightBracket
      · simp only [ite_eq_left hr]
        apply WP.spec_bind (append_entry owner (flag := some false) ext valid means lt hi tokens)
        intro next done
        rw [WP.spec_ok]
        exact done
      · simp only [ite_eq_right hr, failed, Std.bind_ok, WP.spec_ok]
        exact ⟨ext, Or.inl ⟨.SyntaxError endAt, rfl, (fun bad => nomatch bad), rfl⟩⟩
    simp only [ite_eq_left hc]
    have scan : Initial.scan (specSource src) endAt.val .normal mode = .ok (specToken x) :=
      hs.symm
    have order := Initial.scan_progress scan (by
      change specTokenKind x.kind ≠ .eof
      rw [hc]
      decide)
    step with trace.Trace.trace_push_spec t.log x ext.2.1 as ⟨r, log, hp⟩
    rcases hp with ⟨rfl, rfl, hmax⟩ | ⟨rfl, hv, _, ht⟩
    · simp only [failed, Std.bind_ok, WP.spec_ok]
      refine ⟨ext, Or.inl ⟨.TooLarge, rfl, (fun bad => nomatch bad), Or.inr ?_⟩⟩
      exact hmax ▸ (show t.log.live.val ≤ t.log.slots.val.length from ext.2.1)
    have grow := full.Extends.append_log (s := t) hv ht
    have order' : head.items.span.stop.val < x.span.stop.val := Nat.lt_trans lt order.1
    apply WP.spec_bind (append_entry owner (first := first.append {tokens := [specToken x]})
      (flag := some true) (ext.trans grow) (valid.grow grow) (means.grow grow.2.2.1)
      order' order.2 (by simp [ht, tokens, Initial.Derivation.append]))
    intro next done
    rw [WP.spec_ok]
    exact done

theorem process_hit (owner : Owner) {x : dispatch.Value} {start stop : Nat}
    (ext : full.Extends s t) (valid : head.Valid (specSource src) s items)
    (hm : mode = specMode t.mode)
    (rel : dispatch.ElementValue (specSource src) start t x value stop)
    (lt : head.items.span.stop.val < stop) (hi : stop ≤ (specSource src).length)
    (tokens : t.log.tokens.map specToken = s.log.tokens.map specToken ++ first.tokens) :
    after_element src t head (.Ok x) owner ⦃ next out => Processed owner (specSource src) s head items
      (Full.arrayEntryReply (specSource src) mode (.hit value stop first)) next out ⦄ := by
  unfold dispatch.ElementValue at rel
  split at rel
  next omitted =>
    obtain ⟨item, cursor, rfl, rfl, _, _, means⟩ := rel
    rw [Full.arrayEntryReply, ite_eq_left omitted, after_element]
    apply WP.spec_bind (omitted_spec means)
    intro flag eq
    simp only [eq, decide_eq_true_eq, ite_eq_left omitted]
    apply WP.spec_bind (append_entry owner (flag := none) ext (valid.grow ext) means lt hi tokens)
    intro next done
    rw [WP.spec_ok]
    exact done
  next ordinary =>
    rcases rel with ⟨item, rfl, rfl, _, means⟩ | ⟨⟨item, cursor, rfl, rfl, _, _, means⟩, _⟩
    · exact separator_spec owner (endAt := item.span.stop) ext (valid.grow ext) hm means
        ordinary lt hi tokens
    rw [after_element]
    apply WP.spec_bind (omitted_spec means)
    intro flag eq
    simp only [eq, decide_eq_true_eq, ite_eq_right ordinary]
    exact separator_spec owner (endAt := cursor) ext (valid.grow ext) hm means ordinary lt hi tokens

end seedbed_typescript.parser.driver.array_binding
