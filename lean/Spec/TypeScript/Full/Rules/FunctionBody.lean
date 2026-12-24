import Spec.TypeScript.Full.Rules.Parameter
import Spec.TypeScript.Full.Rules.Signature

namespace Spec.TypeScript.Full

open Initial (FunctionKind opt tok)

def functionBody : Body .function_body Node :=
  .tag ⟨"block", by decide⟩ (.ref .block)

def functionParameters {r} (kind : FunctionKind) : Body r Delimited :=
  .map Prod.snd (.seq (signatureDelimiter .leftParen) (.within (.parameters kind) (.ref .parameter_list)))

def functionEnd {r} (kind : FunctionKind) : Body r (Option Node × Nat) :=
  .choice (.map (fun n => (some n, n.span.stop)) (.within (.functionBody kind) (.ref .function_body)))
    (.map (fun p => (none, p)) (checkedStop (.ref .terminator)))

def functionSignature {r} (kind : FunctionKind) :
    Body r (Delimited × Option Node × Option Node × Nat) :=
  .seq (functionParameters kind) (.seq (opt (returnAfter .colon)) (functionEnd kind))

def functionStar {r} (kind : FunctionKind) : Body r (Option Node) :=
  if kind.isGenerator then .map some (tokenNode .star .asteriskToken .nil)
  else .map (fun _ => none) (.negative (tok .star))

def signatureWithBody {r} (kind : FunctionKind) :
    Body r (Option Delimited × Delimited × Option Node × Option Node × Nat) :=
  .seq (opt (.ref .type_parameters)) (functionSignature kind)

end Spec.TypeScript.Full
