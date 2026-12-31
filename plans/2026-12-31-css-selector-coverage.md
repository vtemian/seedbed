# Selectors Level 4 coverage

See the [plan](2026-12-31-css-selectors.md) for the editions and scope.

| Operation | Independent Lean definition | Rust | Proof | Tests |
| --- | --- | --- | --- | --- |
| Fixed pseudo names | `Selector.entries`, `lookup`, `Names` | Generated `CssPseudo` and `PSEUDOS` | `inventory`, `lookup_iff` | Kernel examples and independent Rust role checks |
| Packed lookup | `extend`, `pack`, `byKey` | `extend`, binary search in `lookup` | `extend_bound`, `entry_nonzero`, `pack_exact`, `byKey_eq`, `byKey_iff` in Lean, translation proof pending | Key limits, table order, gaps and leading hyphens |
| Name spans | `decode`, `folded`, `nameKey`, `pseudoRole` | `name_key`, `pseudo_role` | Pending | All 77 names in lowercase, uppercase and escaped forms, added suffixes, truncated escapes, reversed spans and malformed UTF-8 |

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

`pseudo_role` takes the original bytes and the half-open range of the
name, excluding colons and any opening parenthesis. The Lean decoder
reads the entire range. Rust accumulates the key while reading and
stops on an invalid character or overflow. Both use CSS escape decoding
and ASCII case folding. Run `make css-generate` to refresh the constants.
`make generated` and `make verify-css` check them against the index.

## Open

Prove the translated name reader and table lookup against the decoded
spelling relation. Selector productions, functional arguments, list
recovery, byte diagnostics and whole-input validation remain open.
