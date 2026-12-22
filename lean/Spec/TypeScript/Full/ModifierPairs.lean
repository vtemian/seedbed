import Spec.TypeScript.Full.CheckAccessor

namespace Spec.TypeScript.Full

def modifierPair (seen : List Node) (current : Node) :
    Option (Alternative .modifier_check × Span) := do
  let k := current.kind
  let has (prior : Kind) := seen.any (·.kind == prior)
  let anyOf (kinds : List Kind) := kinds.any has
  let order : Alternative .modifier_check × Span := (⟨"order", by decide⟩, current.span)
  let conflict : Alternative .modifier_check × Span := (⟨"conflict", by decide⟩, current.span)
  let ambient : Alternative .modifier_check × Span := (⟨"async_ambient", by decide⟩, current.span)
  if k.visibility then
    if seen.any (·.kind.visibility) then return (⟨"visibility", by decide⟩, current.span)
    if anyOf [.overrideKeyword, .staticKeyword, .accessorKeyword, .readonlyKeyword, .asyncKeyword]
      then return order
    guard (has .abstractKeyword)
    return if k == .privateKeyword then conflict else order
  if [Kind.overrideKeyword, .staticKeyword, .accessorKeyword, .readonlyKeyword, .exportKeyword,
      .declareKeyword, .abstractKeyword, .asyncKeyword].contains k && has k then
    return (⟨"duplicate", by decide⟩, current.span)
  match k with
  | .overrideKeyword =>
    if has .declareKeyword then return conflict
    guard (anyOf [.readonlyKeyword, .accessorKeyword, .asyncKeyword])
    return order
  | .staticKeyword =>
    if anyOf [.readonlyKeyword, .asyncKeyword, .accessorKeyword] then return order
    if has .abstractKeyword then return conflict
    guard (has .overrideKeyword)
    return order
  | .accessorKeyword =>
    guard (anyOf [.readonlyKeyword, .declareKeyword])
    return conflict
  | .readonlyKeyword =>
    guard (has .accessorKeyword)
    return conflict
  | .exportKeyword =>
    guard (anyOf [.declareKeyword, .abstractKeyword, .asyncKeyword])
    return order
  | .defaultKeyword =>
    guard (!has .exportKeyword)
    return order
  | .declareKeyword =>
    if anyOf [.asyncKeyword, .overrideKeyword] then return ambient
    guard (has .accessorKeyword)
    return conflict
  | .abstractKeyword =>
    if anyOf [.staticKeyword, .privateKeyword] then return conflict
    if let some prior := seen.find? (·.kind == .asyncKeyword) then
      return (⟨"conflict", by decide⟩, prior.span)
    guard (anyOf [.overrideKeyword, .accessorKeyword])
    return order
  | .asyncKeyword =>
    if has .declareKeyword then return ambient
    guard (has .abstractKeyword)
    return conflict
  | _ => none

end Spec.TypeScript.Full
