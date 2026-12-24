type Wildcards = [*, Array<?>, ?string, !Date[], Date!, Date?]
type Callback = function(this: T, ?string=, ...number): R
type Factory = function(new: T, module:lib/a.Foo, ?): !T
type Maybe = ?string | number
type Nested = [T | U?, ?U, ...V[]?]
type Named = [x: string?, y?: number]
type Test<T> = T extends U ? A? : B!
const value = x as T ? a : b
const cast = <T?>x
