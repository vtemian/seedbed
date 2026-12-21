import Spec.TypeScript.Full.Tree

namespace Spec.TypeScript.Full

structure Delimited where
  span : Span
  items : Initial.Items Node

abbrev Value (r : Rule) := Initial.ResultKind.interpret Node Delimited (Initial.resultKind r)

abbrev Body (r : Rule) := Initial.Form Value r

end Spec.TypeScript.Full
