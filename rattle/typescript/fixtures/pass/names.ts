class Access {
    get 0() { return 1 }
    set 1n(x: number) {}
    get #value() { return 2 }
    get() {}
    set(x: number) {}
}
interface P { get 1n(): string; set 0(n: string) }
const v = { get 1n() { return 2 }, set [key](x) {}, get: true, set() {} }
export { name as "name-x", "str" as other } from "lib"
export { #field }
