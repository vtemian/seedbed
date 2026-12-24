import Spec.TypeScript.Full.ReadInput
import Spec.TypeScript.Full.ArrayBindingRun
import Spec.TypeScript.Full.CommaItemsRun

namespace Spec.TypeScript.Full

open Initial

def commaCollect {B : Type} (src : Read.Input) (ctx : Context) (items : Items Node)
    (element : Nat → Reply Node) (finish : Items Node → Reply B) : Reply B :=
  bindReply (commaItemsTail src ctx items element) (fun done _ => finish done)

variable {src : Read.Input} {ctx : Context}
  {element : Nat → Reply Node} {items : Items Node} {B : Type}

theorem commaCollect_step (progress : CommaProgress src element) (finish : Items Node → Reply B) :
    commaCollect src ctx items element finish =
      match element items.span.stop with
      | .fail .miss => finish items
      | .fail why => .fail why
      | .hit value q first =>
        match commaAfterReply src ctx items value q with
        | .fail why => .fail why
        | .hit next _ more => prependReply (first.append more)
            (if next.trailingComma then commaCollect src ctx next element finish
              else finish next) := by
  rw [commaCollect, commaItemsTail_succ progress]
  cases element items.span.stop with
  | fail why =>
    cases why
    case miss => exact bindReply_pure items items.span.stop (fun done _ => finish done)
    all_goals rfl
  | hit value q first =>
    dsimp only
    cases commaAfterReply src ctx items value q with
    | fail => rfl
    | hit next stop more =>
      dsimp only
      rw [bind_prepend]
      split
      · rfl
      · rw [bindReply_pure]

end Spec.TypeScript.Full
