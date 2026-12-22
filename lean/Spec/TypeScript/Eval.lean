import Spec.TypeScript.JSDocRead
import Spec.TypeScript.Lexical.Scan

namespace Spec.TypeScript.Initial

def Failure.speculate : Failure → Failure
  | .lexical _ | .syntaxError _ => .miss
  | other => other

def jsxEscape (goal : Goal) (flags : TokenFlags) : Bool :=
  goal == .jsxTag && (flags.fixed || flags.braced)

def gather {α : Type} (step : Nat → Reply α) (pos : Nat) : Nat → Reply (List α)
  | 0 => .fail .noProgress
  | n + 1 =>
    match step pos with
    | .fail .miss => .hit [] pos {}
    | .fail reason => .fail reason
    | .hit value next first =>
      if next ≤ pos then .fail .noProgress
      else match gather step next n with
        | .fail reason => .fail reason
        | .hit values last rest => .hit (value :: values) last (first.append rest)

def gatherThrough {α : Type} (done : α → Bool) (step : Nat → Reply α) (pos : Nat) :
    Nat → Reply (List α)
  | 0 => .fail .noProgress
  | n + 1 =>
    match step pos with
    | .fail reason => .fail reason
    | .hit value next first =>
      if next ≤ pos then .fail .noProgress
      else if done value then .hit [value] next first
      else match gatherThrough done step next n with
        | .fail reason => .fail reason
        | .hit values last rest => .hit (value :: values) last (first.append rest)

def numberAhead (src : Source) (pos : Nat) : Bool :=
  match scanLeading src pos .normal with
  | .error _ => false
  | .ok (_, start) => (readByte src start).any (numberLead src)

def stringAhead (src : Source) (pos : Nat) : Option (List Nat) :=
  match scanLeading src pos .normal with
  | .error _ => none
  | .ok (_, start) =>
    match stringLiteral src start with
    | .ok (some s) => some s.value
    | _ => none

def recognizedTokenError (src : Source) (start : Nat) : DiagnosticKind → Bool
  | .unexpectedByte => src[start]? == some 35
  | .invalidPosition | .invalidUtf8 | .nonTextFile => false
  | _ => true

def malformedKind (src : Source) (start : Nat) (kind : DiagnosticKind) : Option MalformedKind := do
  let first ← readByte src start
  if !recognizedTokenError src start kind then none
  else if first.value == 35 then some .privateName
  else if nameLead first.value then some .name
  else if stringLead first.value then some .string
  else if templateLead first.value .normal then some .template
  else if numberLead src first then some .number
  else none

def malformedToken (src : Source) (pos : Nat) (mode : Mode) : Option MalformedKind :=
  match scanLeading src pos .normal with
  | .error _ => none
  | .ok (_, start) =>
    match goalLexeme src pos start .normal mode with
    | .error d => malformedKind src start d.kind
    | .ok _ => none

def eval {Out} {owner : Rule} (src : Source) (call : Call Out) (ctx : Context) (pos : Nat) :
    {α : Type} → Form Out owner α → Reply α
  | _, .here => .hit pos pos {}
  | _, .context => .hit ctx pos {}
  | _, .source => .hit src pos {}
  | _, .numberAhead => if numberAhead src pos then .hit () pos {} else .fail .miss
  | _, .stringAhead =>
    match stringAhead src pos with
    | some units => .hit units pos {}
    | none => .fail .miss
  | _, .malformedToken =>
    match malformedToken src pos ctx.mode with
    | some kind => .hit kind pos {}
    | none => .fail .miss
  | _, .peek goal =>
    match scan src pos goal ctx.mode with
    | .error d => .fail (.lexical d)
    | .ok t => .hit t pos {}
  | _, .tok goal kind =>
    match scan src pos goal ctx.mode with
    | .error d => .fail (.lexical d)
    | .ok t =>
      if t.kind = kind ∧ t.kind ≠ .eof then .hit t t.span.stop { tokens := [t] }
      else .fail .miss
  | _, .name goal role =>
    match scan src pos goal ctx.mode with
    | .error d => .fail (.lexical d)
    | .ok t =>
      if role.accepts t.kind ∧ t.kind ≠ .eof then
        if jsxEscape goal t.flags then .fail (.syntaxError t.span.start)
        else .hit t t.span.stop { tokens := [t] }
      else .fail .miss
  | _, .ref r => call r ctx pos
  | _, .within scope a => eval src call (ctx.enter scope) pos a
  | _, .seq a b =>
    match eval src call ctx pos a with
    | .fail reason => .fail reason
    | .hit x next first =>
      match eval src call ctx next b with
      | .fail reason => .fail reason
      | .hit y last rest => .hit (x, y) last (first.append rest)
  | _, .scopedSeq scope a b =>
    match eval src call ctx pos a with
    | .fail reason => .fail reason
    | .hit x next first =>
      match eval src call (ctx.enter (scope x)) next b with
      | .fail reason => .fail reason
      | .hit y last rest => .hit (x, y) last (first.append rest)
  | _, .suffix allow head tail =>
    match eval src call ctx pos head with
    | .fail reason => .fail reason
    | .hit x next first =>
      if allow ctx x then
        match eval src call ctx next tail with
        | .fail .miss => .hit (x, none) next first
        | .fail reason => .fail reason
        | .hit y last rest => .hit (x, some y) last (first.append rest)
      else .hit (x, none) next first
  | _, .map f a =>
    match eval src call ctx pos a with
    | .fail reason => .fail reason
    | .hit x next trace => .hit (f x) next trace
  | _, .tag name a =>
    if enabled owner name ctx then
      match eval src call ctx pos a with
      | .fail reason => .fail reason
      | .hit x next trace =>
        .hit x next { trace with marks := ⟨owner, name.val, pos, next⟩ :: trace.marks }
    else .fail .miss
  | _, .guard f a =>
    match eval src call ctx pos a with
    | .fail reason => .fail reason
    | .hit x next trace => if f ctx x then .hit x next trace else .fail .miss
  | _, .validate issue a =>
    match eval src call ctx pos a with
    | .fail reason => .fail reason
    | .hit x next trace =>
      match issue ctx x with
      | none => .hit x next trace
      | some p => .fail (.syntaxError p)
  | _, .choice a b =>
    match eval src call ctx pos a with
    | .fail .miss => eval src call ctx pos b
    | other => other
  | _, .look a =>
    match eval src call ctx pos a with
    | .fail reason => .fail reason.speculate
    | .hit _ _ _ => .hit () pos {}
  | _, .observe a =>
    match eval src call ctx pos a with
    | .fail reason => .fail reason
    | .hit value _ _ => .hit value pos {}
  | _, .attempt a =>
    match eval src call ctx pos a with
    | .fail reason => .fail reason.speculate
    | other => other
  | _, .cut a =>
    match eval src call ctx pos a with
    | .fail .miss => .fail (.syntaxError pos)
    | other => other
  | _, .many a =>
    gather (fun p => eval src call ctx p a) pos (src.length - pos + 1)
  | _, .through done a =>
    gatherThrough done (fun p => eval src call ctx p a) pos (src.length - pos + 1)

def jsdocEntry : Option Nat → Rule → Nat → Option Nat
  | some start, _, _ => some start
  | none, .jsdoc_parameter_type, pos => some pos
  | none, _, _ => none

def runFrom {Out} (grammar : Grammar Out) (src : Source) : Nat → Option Nat → Call Out
  | 0, _ => fun _ _ _ => .fail .exhausted
  | depth + 1, entry => fun r ctx pos =>
    match grammar r with
    | none => .fail (.pending r)
    | some body =>
      let start := jsdocEntry entry r pos
      eval src (runFrom grammar src depth start) ctx pos (body.inJSDoc start)

@[simp] theorem runFrom_zero {Out} (grammar : Grammar Out) (src : Source) (entry : Option Nat)
    (r : Rule) (ctx : Context) (p : Nat) :
    runFrom grammar src 0 entry r ctx p = .fail .exhausted := rfl

def run {Out} (grammar : Grammar Out) (src : Source) (depth : Nat) : Call Out :=
  runFrom grammar src depth none

def runFile {Out} (grammar : Grammar Out) (src : Source) (ctx : Context) (depth : Nat) :
    Reply (Out .file × Token) :=
  match run grammar src depth .file ctx 0 with
  | .fail .miss => .fail (.syntaxError 0)
  | .fail reason => .fail reason
  | .hit value next trace =>
    match scan src next .normal ctx.mode with
    | .error d => .fail (.lexical d)
    | .ok t =>
      if t.kind = .eof then
        .hit (value, t) t.span.stop { trace with tokens := trace.tokens ++ [t] }
      else .fail (.syntaxError t.span.start)

end Spec.TypeScript.Initial
