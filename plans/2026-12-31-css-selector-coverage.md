# Selectors Level 4 coverage

See the [plan](2026-12-31-css-selectors.md) for the editions and scope.

| Operation | Independent Lean definition | Rust | Proof | Tests |
| --- | --- | --- | --- | --- |
| Fixed pseudo names | `Selector.entries`, `lookup`, `Names` | Pending | `inventory`, `lookup_iff` | Kernel examples for roles, suffixes and an unknown name |
| Packed lookup | `extend`, `pack`, `byKey` | Pending | `extend_bound`, `entry_nonzero`, `pack_exact`, `byKey_eq`, `byKey_iff` | Long names, non-ASCII input and leading hyphens |

The inventory contains 77 distinct ASCII spellings. `Names` requires
an exact decoded span using CSS escapes and ASCII case folding. A name
alone does not establish that its argument, position or colon count
is valid. The open-ended WebKit pseudo-element prefix needs a separate
test outside the fixed table.

The key starts at one, then appends five bits for each lowercase ASCII
letter or hyphen. The leading one distinguishes leading hyphens from
missing characters. Zero absorbs invalid characters and overflow.
Every registered name has a nonzero key. For any input, equality with
a registered key implies equality of the entire decoded spelling.

## Open

The translated name reader and table lookup, selector productions,
functional arguments, list recovery, byte diagnostics and whole-input
validation remain open. No Rust acceptance result follows from these
inventory theorems alone.
