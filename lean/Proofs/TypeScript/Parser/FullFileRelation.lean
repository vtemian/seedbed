import Proofs.TypeScript.Parser.DriverReady
import Proofs.TypeScript.Parser.FullHintBoundary
import Spec.TypeScript.Full.FirstPassRun
import Spec.TypeScript.Lexical.Utf8
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.full.file

open Spec.TypeScript

def FileKind.spec : FileKind → Spec.TypeScript.FileKind
  | .Ts => .ts
  | .Tsx => .tsx
  | .Mts => .mts
  | .Cts => .cts
  | .Dts => .dts
  | .Dmts => .dmts
  | .Dcts => .dcts

def Syntax (e : error.ParseError) (why : Initial.Failure) : Prop :=
  match e with
  | .Miss => why = .miss
  | .Lexical d => why = .lexical (specLexError d)
  | .SyntaxError p => why = .syntaxError p.val
  | .Exhausted | .TooLarge => False

def Saved : Option error.ParseError → Option Initial.Failure → Prop
  | none, none => True
  | some e, some why => Syntax e why
  | _, _ => False

theorem Saved.isSome {a : Option error.ParseError} {b : Option Initial.Failure} (h : Saved a b) :
    a.isSome = b.isSome := by
  cases a <;> cases b <;> simp only [Saved] at h <;> rfl

abbrev itemRun (src : Source) (d : Nat) (kind : Spec.TypeScript.FileKind) (pass : Full.FilePass)
    (pos : Nat) :=
  Initial.run Full.grammar src d .statement_list_item (pass.context kind) pos

inductive Limit (src : Source) (depth : Nat) : dispatch.StageError → Prop where
  | exhausted {kind pass pos} : pos ≤ src.length →
      itemRun src depth kind pass pos = .fail .exhausted → Limit src depth (.Parse .Exhausted)
  | capacity (s : full.Parser) : s.log.Valid →
      (U32.max < s.nodes.val.length ∨ Usize.max ≤ s.log.slots.val.length) → Limit src depth (.Parse .TooLarge)

theorem Limit.resources {src : Source} {depth : Nat} {e : dispatch.StageError}
    (limited : Limit src depth e) :
    e = .Parse .Exhausted ∨ e = .Parse .TooLarge := by
  cases limited with
  | exhausted => exact .inl rfl
  | capacity => exact .inr rfl

theorem Limit.no_pending {src : Source} {depth : Nat} {e : dispatch.StageError}
    (limited : Limit src depth e) (target : rule.Rule) : e ≠ .Pending target := by
  rcases limited.resources with rfl | rfl <;> intro eq <;> cases eq

theorem Limit.enough {src : Source} {depth : Nat} {e : dispatch.StageError}
    (limited : Limit src depth e) (budget : Full.ranks.fuel src ≤ depth) :
    e = .Parse .TooLarge := by
  cases limited with
  | @exhausted kind pass pos bound refused =>
    have settled := Initial.Ranks.run_settled (ctx := pass.context kind) Full.grammar_checked
      (r := .statement_list_item) rfl bound
      (Nat.lt_of_lt_of_le (Full.ranks.enough src pos .statement_list_item) budget)
    unfold itemRun at refused
    rw [refused] at settled
    exact False.elim settled
  | capacity => rfl

def ElementPost (src : Source) (s : full.Parser) (q : full.Request)
    (kind : Spec.TypeScript.FileKind) (pass : Full.FilePass)
    (r : core.result.Result full.Parsed dispatch.StageError) (t : full.Parser) : Prop :=
  full.Extends s t ∧
  match r with
  | .Err err => t.log.entries = s.log.entries ∧ (Limit src q.depth.val err ∨
      ∃ e why, err = .Parse e ∧ Syntax e why ∧ Full.elementReply src kind pass q.pos.val = .fail why)
  | .Ok item => ∃ e : Full.FileElement src kind, e.start = q.pos.val ∧ e.pass = pass ∧
      full.NodeRel src t item e.node e.stop ∧
      t.log.observed = s.log.observed ++ e.trace.observed

structure FirstElement.Valid {kind : Spec.TypeScript.FileKind}
    (src : Source) (s : full.Parser) (x : FirstElement) (e : Full.FirstElement src kind) : Prop where
  start : e.item.start = x.start.val
  node : full.NodeRel src s x.item e.item.node e.item.stop
  diagnostic : Saved x.diagnostic e.diagnostic
  bound : x.tokens.stop.val ≤ s.log.entries.length
  observed : trace.report ((s.log.entries.take x.tokens.stop.val).drop x.tokens.start.val) =
    Full.HintReport.ofTrace e.item.trace
  tokens : ∃ before after, s.log.tokens.map specToken = before ++ e.item.trace.tokens ++ after ∧
    x.tokens.start.val = before.length ∧ x.tokens.stop.val = (before ++ e.item.trace.tokens).length

inductive Entries {kind : Spec.TypeScript.FileKind} (src : Source) (s : full.Parser) :
    List FirstElement → Full.FirstRows src kind → Prop where
  | nil : Entries src s [] []
  | cons {x : FirstElement} {e : Full.FirstElement src kind} {xs es} :
      x.Valid src s e → Entries src s xs es → Entries src s (x :: xs) (e :: es)

structure FirstPass.Valid (src : Source) (x : FirstPass)
    (first : Full.FirstRows src x.kind.spec) : Prop where
  utf8 : validateUtf8 src 0 = none
  read : Full.firstPass src x.kind.spec 0 (Nat.zero_le _) = .ok first
  mode : x.kind.spec.mode = specMode x.state.mode
  log : x.state.log.Valid
  entries : Entries src x.state x.entries.val first
  stop : x.stop.val = (first.getLast?.map (·.item.stop)).getD 0
  endToken : ∃ t, Initial.scan src x.stop.val .normal x.kind.spec.mode = .ok t ∧
    t.kind = .eof ∧ t.span = specSpan x.eof ∧
    x.state.log.tokens.map specToken = (first.flatMap fun e => e.item.trace.tokens) ++ [t]

def FirstResult (src : Source) (kind : FileKind) (depth : Nat) :
    core.result.Result FirstPass dispatch.StageError → Prop
  | .Err error => Limit src depth error ∨ ∃ e why, error = .Parse e ∧ Syntax e why ∧
      (match validateUtf8 src 0 with
       | some issue => why = .lexical issue
       | none => Full.firstPass src kind.spec 0 (Nat.zero_le _) = .error why)
  | .Ok x => x.kind = kind ∧ ∃ first, x.Valid src first

variable {src : Source} {kind : Spec.TypeScript.FileKind} {s t : full.Parser}
  {x : FirstElement} {e : Full.FirstElement src kind} {xs : List FirstElement}
  {es : Full.FirstRows src kind}

theorem FirstElement.Valid.grow (h : x.Valid src s e) (ext : full.Extends s t) :
    x.Valid src t e := by
  obtain ⟨before, after, seen, first, last⟩ := h.tokens
  have size := Nat.le_trans h.bound ext.2.2.2.length_le
  obtain ⟨suffix, he⟩ := ext.2.2.2
  refine ⟨h.start, h.node.grow ext, h.diagnostic, size, ?_, before,
    after ++ (suffix.map trace.Slot.token).map specToken, ?_, first, last⟩
  · rw [← he, List.take_append_of_le_length h.bound]
    exact h.observed
  · have eq : t.log.tokens = s.log.tokens ++ suffix.map trace.Slot.token := by
      simp only [trace.Trace.tokens, ← he, List.map_append]
    rw [eq, List.map_append, seen, List.append_assoc]

theorem Entries.grow (h : Entries src s xs es) (ext : full.Extends s t) : Entries src t xs es := by
  induction h with
  | nil => exact .nil
  | cons head _ rest => exact .cons (head.grow ext) rest

theorem Entries.push (h : Entries src s xs es) (last : x.Valid src s e) :
    Entries src s (xs ++ [x]) (es ++ [e]) := by
  induction h with
  | nil => exact .cons last .nil
  | cons head _ rest => exact .cons head rest

end seedbed_typescript.parser.full.file
