import Proofs.TypeScript.Parser.DriverArrowKind
import Spec.TypeScript.Full.ArrowSimpleRun
open Aeneas Aeneas.Std Result

namespace seedbed_typescript.parser.driver.arrow_read

open Spec.TypeScript

def parameterPos (modifier : Option token.Token) (pos : Usize) : Usize :=
  match modifier with
  | none => pos
  | some kw => kw.span.stop

def modifierNode (ctx : Initial.Context) (kw : token.Token) : Full.Node :=
  Full.Node.inContext ctx (specSpan kw.span) .asyncKeyword .nil

def modifiers (ctx : Initial.Context) (pos : Usize) (modifier : Option token.Token) :
    Option (Initial.Items Full.Node) :=
  (modifier.map (modifierNode ctx)).map (Full.arrowSingleton pos.val)

def Lead.start (l : Lead) : Usize := (l.modifier.getD l.parameter).span.start

def Lead.parameterStart (l : Lead) (pos : Usize) : Usize := parameterPos l.modifier pos

def Lead.identifier (l : Lead) (ctx : Initial.Context) : Full.Node :=
  Full.Node.inContext ctx (specSpan l.parameter.span) .identifier (.derived .nil)

def Lead.parameterNode (l : Lead) (ctx : Initial.Context) : Full.Node :=
  Full.Node.parameter ctx none (l.identifier ctx) none none none l.parameter.span.stop.val

def Lead.head (l : Lead) (ctx : Initial.Context) (pos : Usize) : Full.ArrowHead :=
  ⟨l.start.val, modifiers ctx pos l.modifier, none,
    Full.arrowSingleton (l.parameterStart pos).val (l.parameterNode ctx), none, specToken l.marker⟩

def Lead.tokens (l : Lead) : List Token :=
  l.modifier.toList.map specToken ++ [specToken l.parameter, specToken l.marker]

def Lead.Scanned (l : Lead) (src : Full.Read.Input) (ctx : Initial.Context) (pos : Usize) : Prop :=
  (∀ kw, l.modifier = some kw → Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes pos.val .normal = .ok (specToken kw)) ∧
  Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes (l.parameterStart pos).val .normal = .ok (specToken l.parameter) ∧
  Initial.Doc.Reader.scan ⟨ctx.mode, src.entry⟩ src.bytes l.parameter.span.stop.val .normal = .ok (specToken l.marker)

def ReadPost (src : Full.Read.Input) (ctx : Initial.Context) (pos : Usize)
    (r : core.result.Result Lead error.ParseError) (answer : Initial.Reply Full.ArrowHead) : Prop :=
  match r with
  | .Ok lead =>
    ∃ tr, answer = .hit (lead.head ctx pos) lead.marker.span.stop.val tr ∧
      tr.observed = Full.HintReport.bare lead.tokens ∧ lead.Scanned src ctx pos
  | .Err .Miss => answer = .fail .miss
  | .Err .Exhausted => answer = .fail .exhausted
  | .Err _ => False

end seedbed_typescript.parser.driver.arrow_read
