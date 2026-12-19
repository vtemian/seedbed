import "start"
import type { Config as C } from "config"
import meta, { type Foo, "foreign-name" as local, default as other } from "m" with { type: "json" }
import * as util from "util"
import defer * as late from "later"
import legacy = require("node:fs")
export import nested = util.a.b
export as namespace API
export * from "other"
export type * as Types from "types"
export { local as "new-name", type Foo }
export = util

using handle = open()
await using second = get()
outer: for (let i = 0, j = 1; i < j; i++) {
    if (i) continue outer
    else break
}
for (const key in map) with (map) print(key)
for await (const item of xs) consume(item)
for (;;) break
while (ready) ;
do { step() } while (!done)
switch (input) {
    case 0:
    case 1: debugger; break
    default: throw input
}
try { run() } catch (e: unknown) { throw e } finally { close() }
try {} catch {}
function done() {
    return
    next()
}
let [left, right] = values
let {key} = record
let.value
for (using of = open(); ready;) break
for (using of values) consume(using)
