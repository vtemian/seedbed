import Spec.TypeScript.JSDocExpand

namespace Spec.TypeScript.Initial.Doc

def eval {Out} {owner : Rule} (entry : Option Nat) (src : Source) (call : Call Out) (ctx : Context) (pos : Nat) :
    {α : Type} → Form Out owner α → Reply α
  | _, .here => .hit pos pos {}
  | _, .context => .hit ctx pos {}
  | _, .source => .hit src pos {}
  | _, .numberAhead => if numberAhead src (Reader.probe ⟨ctx.mode, entry⟩ src pos) then .hit () pos {} else .fail .miss
  | _, .stringAhead =>
    match stringAhead src (Reader.probe ⟨ctx.mode, entry⟩ src pos) with
    | some units => .hit units pos {}
    | none => .fail .miss
  | _, .malformedToken =>
    match malformedToken src (Reader.probe ⟨ctx.mode, entry⟩ src pos) ctx.mode with
    | some kind => .hit kind pos {}
    | none => .fail .miss
  | _, .peek goal =>
    match Reader.scan ⟨ctx.mode, entry⟩ src pos goal with
    | .error d => .fail (.lexical d)
    | .ok t => .hit t pos {}
  | _, .tok goal kind =>
    match Reader.scan ⟨ctx.mode, entry⟩ src pos goal with
    | .error d => .fail (.lexical d)
    | .ok t =>
      if t.kind = kind ∧ t.kind ≠ .eof then .hit t t.span.stop { tokens := [t] }
      else .fail .miss
  | _, .name goal role =>
    match Reader.scan ⟨ctx.mode, entry⟩ src pos goal with
    | .error d => .fail (.lexical d)
    | .ok t =>
      if role.accepts t.kind ∧ t.kind ≠ .eof then
        if jsxEscape goal t.flags then .fail (.syntaxError t.span.start)
        else .hit t t.span.stop { tokens := [t] }
      else .fail .miss
  | _, .ref r => call r ctx pos
  | _, .within scope a => eval entry src call (ctx.enter scope) pos a
  | _, .seq a b =>
    match eval entry src call ctx pos a with
    | .fail reason => .fail reason
    | .hit x next first =>
      match eval entry src call ctx next b with
      | .fail reason => .fail reason
      | .hit y last rest => .hit (x, y) last (first.append rest)
  | _, .scopedSeq scope a b =>
    match eval entry src call ctx pos a with
    | .fail reason => .fail reason
    | .hit x next first =>
      match eval entry src call (ctx.enter (scope x)) next b with
      | .fail reason => .fail reason
      | .hit y last rest => .hit (x, y) last (first.append rest)
  | _, .suffix allow head tail =>
    match eval entry src call ctx pos head with
    | .fail reason => .fail reason
    | .hit x next first =>
      if allow ctx x then
        match eval entry src call ctx next tail with
        | .fail .miss => .hit (x, none) next first
        | .fail reason => .fail reason
        | .hit y last rest => .hit (x, some y) last (first.append rest)
      else .hit (x, none) next first
  | _, .map f a =>
    match eval entry src call ctx pos a with
    | .fail reason => .fail reason
    | .hit x next trace => .hit (f x) next trace
  | _, .tag name a =>
    if enabled owner name ctx then
      match eval entry src call ctx pos a with
      | .fail reason => .fail reason
      | .hit x next trace =>
        .hit x next { trace with marks := ⟨owner, name.val, pos, next⟩ :: trace.marks }
    else .fail .miss
  | _, .guard f a =>
    match eval entry src call ctx pos a with
    | .fail reason => .fail reason
    | .hit x next trace => if f ctx x then .hit x next trace else .fail .miss
  | _, .validate issue a =>
    match eval entry src call ctx pos a with
    | .fail reason => .fail reason
    | .hit x next trace =>
      match issue ctx x with
      | none => .hit x next trace
      | some p => .fail (.syntaxError p)
  | _, .choice a b =>
    match eval entry src call ctx pos a with
    | .fail .miss => eval entry src call ctx pos b
    | other => other
  | _, .look a =>
    match eval entry src call ctx pos a with
    | .fail reason => .fail reason.speculate
    | .hit _ _ _ => .hit () pos {}
  | _, .observe a =>
    match eval entry src call ctx pos a with
    | .fail reason => .fail reason
    | .hit value _ _ => .hit value pos {}
  | _, .attempt a =>
    match eval entry src call ctx pos a with
    | .fail reason => .fail reason.speculate
    | other => other
  | _, .cut a =>
    match eval entry src call ctx pos a with
    | .fail .miss => .fail (.syntaxError pos)
    | other => other
  | _, .many a =>
    gather (fun p => eval entry src call ctx p a) pos (src.length - pos + 1)
  | _, .through done a =>
    gatherThrough done (fun p => eval entry src call ctx p a) pos (src.length - pos + 1)

def run {Out} (grammar : Grammar Out) (src : Source) : Nat → Option Nat → Call Out
  | 0, _ => fun _ _ _ => .fail .exhausted
  | depth + 1, entry => fun r ctx pos =>
    match grammar r with
    | none => .fail (.pending r)
    | some body =>
      let start := jsdocEntry entry r pos
      eval start src (run grammar src depth start) ctx pos body

theorem eval_plain {Out r α} (src : Source) (call : Call Out) (ctx : Context) (pos : Nat)
    (a : Form Out r α) : eval none src call ctx pos a = Initial.eval src call ctx pos a := by
  induction a generalizing ctx pos <;>
    simp only [eval, Initial.eval, scan_plain, Reader.probe, Reader.star, shifted, *] <;> rfl

end Spec.TypeScript.Initial.Doc
