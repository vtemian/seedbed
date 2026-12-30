import Spec.Rust.Block

namespace Spec.Rust

inductive BlockBody (src : Source) : Nat → Nat → Prop
  | close {pos stop} (hc : afterPair src pos 42 47 = some stop) : BlockBody src pos stop
  | byte {pos stop} (hp : pos < src.length) (ho : afterPair src pos 47 42 = none)
      (hc : afterPair src pos 42 47 = none) (rest : BlockBody src (pos + 1) stop) :
      BlockBody src pos stop
  | nested {pos body finish stop} (style : CommentStyle)
      (ho : afterPair src pos 47 42 = some body) (hs : blockStyle src body = style)
      (child : BlockBody src body finish) (rest : BlockBody src finish stop) :
      BlockBody src pos stop

example : BlockBody [47, 42, 33, 42, 47, 42, 47] 0 7 :=
  .nested (body := 2) (finish := 5) .inner rfl rfl
    (.byte (by decide) rfl rfl (.close rfl)) (.close rfl)

end Spec.Rust
