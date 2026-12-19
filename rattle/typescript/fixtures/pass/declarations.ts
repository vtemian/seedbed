export declare namespace API.V2 {
    export interface Read<T> extends Iterable<T> { get value(): T }
    export type R<T> = Read<T> & { id: string }
    export const enum Mode { On = 1, Off }
    function get<T>(key: string, ...args: T[]): T
}
@log("test")
export abstract class Container<T> extends Base<T> implements API.V2.Read<T> {
    static { bootstrap() }
    #name!: string
    constructor(public readonly data: T, private count = 0) { super(data) }
    get value(): T { return this.data }
    set value(v: T) { this.data = v }
    abstract map<V>(f: (item: T) => V): V
    async *values() { yield this.value }
}
const { x: [a, , b = 1], ...rest } = item
const dynamic = class extends makeBase<string>() {
    ;
    override accessor current: bigint = 0n
}
type Instance = typeof dynamic
