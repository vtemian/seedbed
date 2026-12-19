type Choice<T> = T extends readonly [infer H extends string, ...infer R]
  ? `get${Capitalize<H>}${R["length"]}`
  : never
type Options<in out T extends object = {}> = {
  -readonly [K in keyof T as `is${K & string}`]+?: T[K] | undefined
}
type Callback = <const T>(x: unknown, y?: string) => x is T
type Check = (x: unknown) => asserts x is Callback
type Builder<T> = abstract new (...args: any[]) => T
type Shapes = [x: string, y?: -42, ...zs: true[]] | [null, 1n?, ...number[]]
type Namespace = typeof import("mod").ns.fn<string>
type Item = import("pkg", { with: { "resolution-mode": "import" } }).Item
type Literal = | `hello` | false | -1n | "name" | undefined
type Factory = (Callback & Check) | ((a: object) => unknown)
type Deep = Lib.Types.Dict<<A>(a: A) => A>
const exact = [1, "two"] as const
interface Service<T> {
  readonly [id: string]: T
  (x: T): asserts x
  new <U extends T>(x: U): Service<U>
  get field(): T
  set field(x: T)
  handle?(arg: T): this is Service<T>
  readonly tag?: unique symbol
  [Symbol.iterator](): Iterator<T>
}
