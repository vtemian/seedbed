import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ReadStage
import Spec.TypeScript.Full.ReadStructural
import Spec.TypeScript.Full.ReadTerminator
import Spec.TypeScript.Full.ForHeadRun

namespace Spec.TypeScript.Full

open Initial

def forSemi (src : Read.Input) (ctx : Context) (pos : Nat) (required : Bool) : Reply Token :=
  markReply .for_separator "explicit" pos
    (if required then typeCloseRequired src ctx pos .semicolon else importToken src ctx pos .semicolon)

def forOptional (ctx : Context) (pos : Nat) (call : Call Value) : Reply (Option Node) :=
  optReply pos (call .expression (ctx.enter .allowIn) pos)

def forClassic (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply ForTail :=
  bindReply (forSemi src ctx pos false) fun _ p =>
    bindReply (forOptional ctx p call) fun test q =>
      bindReply (forSemi src ctx q true) fun _ r =>
        bindReply (forOptional ctx r call) fun step last => .hit (.classic test step) last {}

def forKeys (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply ForTail :=
  bindReply (importWord src ctx pos .kwIn) fun _ p =>
    bindReply (statementRead src ctx p call) fun expr last => .hit (.keys expr) last {}

def forValue (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply Node :=
  recoverExpression src ctx pos (call .assignment_expression
    ((ctx.enter .allowIn).enter .freshAssignment) pos)

def forValues (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value) : Reply ForTail :=
  bindReply (importWord src ctx pos .kwOf) fun _ p =>
    bindReply (forValue src ctx p call) fun expr last => .hit (.values expr) last {}

def forPartReply (src : Read.Input) (ctx : Context) (pos : Nat) (call : Call Value)
    (label : String) (arg : Reply ForTail) : Reply (ForTail × Node) :=
  markReply .for_statement label pos
    (bindReply arg fun tail q =>
      bindReply (typeCloseRequired src ctx q .rightParen) fun _ next =>
        bindReply (branchBody src ctx next call) fun body last => .hit (tail, body) last {})

variable {src : Read.Input} {call : Call Value} {ctx : Context} {pos d : Nat} {extra : Rule → Bool}

private theorem first_sep :
    Read.run (incremental extra) src (d + 1) .for_separator ctx pos =
      bindReply (forSemi src ctx pos false) (fun t q => .hit (.written t.span) q {}) := by
  rw [Read.incremental_available rfl]
  change Read.run grammar src (d + 1) .for_separator ctx pos = _
  rw [Read.run_for_separator_step, forSemi]
  simp only [Bool.false_eq_true, ↓reduceIte, importToken]
  cases Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => rfl
  | ok t => by_cases h : t.kind = .semicolon <;> simp [h, writtenReply, markReply, bindReply,
      Derivation.append]

private theorem second_sep :
    Doc.eval (owner := .for_statement) src.entry src.bytes (Read.run (incremental extra) src (d + 1)) ctx pos
      (.map Prod.snd (.seq (signatureDelimiter .semicolon) (.ref .for_separator))) =
      bindReply (forSemi src ctx pos true) (fun t q => .hit (.written t.span) q {}) := by
  rw [Doc.eval, Doc.eval, signatureDelimiter, Doc.eval, Doc.eval]
  cases hs : Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos .normal with
  | error => simp [forSemi, typeCloseRequired, hs, markReply, bindReply]
  | ok t =>
    by_cases h : t.kind = .semicolon
    · simp [h, Doc.eval_ref, first_sep, forSemi, typeCloseRequired, importToken, hs, markReply,
        bindReply, Derivation.append]
    simp [h, forSemi, typeCloseRequired, hs, markReply, bindReply]

private theorem eval_classic :
    Doc.eval src.entry src.bytes (Read.run (incremental extra) src (d + 1)) ctx pos classicTail =
      forClassic src ctx pos (Read.run (incremental extra) src (d + 1)) := by
  rw [classicTail, Doc.eval_map, Doc.eval_seq]
  have next (q : Nat) := second_sep (src := src) (extra := extra) (d := d) (ctx := ctx) (pos := q)
  simp only [Doc.eval_seq, Doc.eval_ref, first_sep, next, Doc.eval_opt, Doc.eval_within,
    bindReply_assoc, bindReply_pure, forClassic, forOptional]

private theorem part_eq (label : Alternative .for_statement) (part : Body .for_statement ForTail)
    (active : enabled .for_statement label ctx = true) :
    Doc.eval src.entry src.bytes call ctx pos (forPart label part) =
      forPartReply src ctx pos call label.val (Doc.eval src.entry src.bytes call ctx pos part) := by
  rw [forPart, Doc.eval_tag, ite_eq_left active]
  simp only [Doc.eval_map, Doc.eval_seq, eval_statementBody (src := src),
    eval_importRequired (src := src) (k := .rightParen) (by decide), bindReply_assoc, bindReply_pure, forPartReply]

theorem eval_forTail (d : Nat) :
    let read := Read.run (incremental extra) src (d + 1)
    Doc.eval src.entry src.bytes read ctx pos forTail =
      choiceReply (forPartReply src ctx pos read "classic" (forClassic src ctx pos read))
        (choiceReply (forPartReply src ctx pos read "in" (forKeys src ctx pos read))
          (forPartReply src ctx pos read "of" (forValues src ctx pos read))) := by
  dsimp only
  rw [forTail, Doc.eval_choice, Doc.eval_choice, part_eq _ _ (by rfl), part_eq _ _ (by rfl),
    part_eq _ _ (by rfl), eval_classic (src := src)]
  simp only [Doc.eval_map, Doc.eval_seq, eval_statementOperand (src := src), eval_importWord (src := src) (k := .kwIn) (by decide),
    eval_importWord (src := src) (k := .kwOf) (by decide), Doc.eval_within, Doc.eval_choice, Doc.eval_ref,
    missingExpression_result, bindReply_assoc, bindReply_pure, forKeys, forValues, forValue,
    recoverExpression]
  rfl

end Spec.TypeScript.Full
