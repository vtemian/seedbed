# Selectors Level 4 coverage

See the [plan](2026-12-31-css-selectors.md) for the editions and scope.

| Operation | Independent Lean definition | Rust | Proof | Tests |
| --- | --- | --- | --- | --- |
| Fixed pseudo names | `Selector.entries`, `lookup`, `Names` | Generated `CssPseudo` and `PSEUDOS` | `inventory`, `lookup_iff`, `table_valid` | Kernel examples and independent Rust role checks |
| Packed lookup | `extend`, `pack`, `byKey` | `extend`, binary search in `lookup` | `extend_bound`, `entry_nonzero`, `pack_exact`, `byKey_eq`, `byKey_iff`, `extend_spec`, `lookup_spec` | Key limits, table order, gaps and leading hyphens |
| Name spans | `decode`, `folded`, `nameKey`, `pseudoRole` | `name_key`, `pseudo_role` | `folded_iff`, `name_key_spec`, `pseudo_role_spec`, `pseudo_role_exact` | All 77 names in lowercase, uppercase and escaped forms, added suffixes, truncated escapes, reversed spans and malformed UTF-8 |
| Decoded name prefixes | `namePrefixEnd` | `name_prefix_end` | `name_prefix_end_spec`, `namePrefixEnd_exact`, `namePrefixEnd_full` | Escaped spelling, cut inside an escape, trailing digits, empty and reversed spans |
| Named namespaces | `sameName`, `namespaceBound` | `namespace_bound` | `namespaceBound_iff`, `same_name_spec`, `namespace_bound_spec` | Case, escapes, Unicode normalization, empty bindings, partial spans and malformed bytes |
| Attribute contents | `attrSymbol`, `Attribute.shift`, `attributeStep`, `attributeComplete` | `attribute_step`, `attribute_complete` | `attribute_step_spec`, `attribute_complete_spec` | All six matchers, namespace bars, modifiers, comments, whitespace, invalid values and incomplete input |
| Attribute binding and errors | `advanceAttribute` | `advance_attribute` | `advance_attribute_spec`, `advanceAttribute_origin`, `advanceAttribute_unknown` | Original byte ranges, escaped prefix, case mismatch, unbound prefix and matcher ambiguity |
| Selector positions | `atom`, `Position.shift`, `selectorStep`, `selectorComplete` | `selector_step`, `selector_complete` | `shift_comment`, `selector_step_spec`, `selector_complete_spec` | Type, universal, ID and class selectors, adjacency, incomplete names, relative and column combinators |
| Type selector binding and errors | `advanceSelector` | `advance_selector` | `advance_selector_spec`, `advanceSelector_origin`, `advanceSelector_unknown` | Escaped and unbound prefixes, multi-byte ranges, comment gaps, wildcard names and adjacent bars |
| Fixed pseudo forms and subjects | `pseudoForm`, `follow`, `pseudoStep` | `pseudo_step` | `pseudo_step_spec`, `pseudoStep_realOnly` | Legacy names, functional forms, real-only arguments, user actions, logical combinations and sub-pseudo-elements |
| Pseudo token and context | `tokenRole`, `readPseudo` | `read_pseudo` | `read_pseudo_spec`, `readPseudo_nested`, `readPseudo_error` | Escaped names, WebKit compatibility, long suffixes, colon counts, nested `:has()` and diagnostic ranges |
| Direction, language and highlight arguments | `reservedName`, `argumentStep`, `argumentComplete` | `argument_step`, `argument_complete` | `reservedName_iff`, `invalid_absorbs`, `argument_step_spec`, `argument_complete_spec` | Empty lists, commas, wildcards, strings, escaped identifiers and reserved names |
| An+B name and unit | `nTerm`, `digitTail` | `n_term`, `digit_tail` | `digitTail_step`, `nTerm_eq`, `digit_tail_loop_spec`, `n_term_spec` | Escaped letters, hyphens and digits, 4,096 digits, non-ASCII digits, malformed bytes and truncated spans |
| An+B tokens | `anbName`, `anbNumber`, `anbToken` | `anb_token` | `anb_token_spec` | Signs, integer flags, exponents, coefficients, escapes, parity, filter keywords and trivia |
| An+B formulas | `Anb.shift`, `anbStep`, `anbComplete` | `anb_step`, `anb_complete` | `anb_filter_iff`, `anb_step_spec`, `anb_complete_spec` | Optional signs, attached and separate offsets, whitespace, comments, incomplete formulas and filter permission |
| Selector member | `memberAllows`, `advanceMember` | `advance_member` | `advanceMember_origin`, `advance_member_spec` | Pseudo-element adjacency, escape terminators, logical subjects, nested `:has()`, literal and escaped ampersands |

The inventory contains 77 distinct ASCII spellings. `Names` requires
an exact decoded span using CSS escapes and ASCII case folding. A name
alone does not establish that its argument, position or colon count
is valid. The WebKit prefix rule is separate from the fixed table.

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

`name_prefix_end` returns the byte offset immediately after the requested
lowercase spelling. The offset includes whitespace consumed as an escape
terminator and cannot exceed the supplied limit. The remaining bytes
need no decoding. An endpoint equal to the limit is equivalent to an
exact `name_matches` result.

`namespace_bound` tests a nonempty prefix span against the caller's
decoded code point sequences. The comparison is case-sensitive, without
Unicode normalization. Rust compares against one binding at a time
without allocating. The selector grammar handles `*|` and `|` separately.

Fold `attribute_step` from `CssAttribute::Start` over the tokens between
the brackets. Check `attribute_complete` at the end. After a bare name
and a bar, skip comments. Whitespace at this point is an error.
An equals sign completes the `|=` matcher and moves `Bar` to `Value`.
An identifier moves `Bar` to `After` and requires resolution of the
saved namespace prefix.
The transition proof covers all 11 states and 10 input classes.

For namespace checking, start `CssAttributeCursor` with phase `Start`
and the opening bracket as the saved token. `advance_attribute` saves
the first bare name, including any escape terminator. It reports an
unknown prefix at that token and invalid syntax at the current token.
The enclosing grammar checks completion at the closing boundary.

`selector_step` tracks the token position within a selector from
`Start` or `Relative`.
A comment preserves the current position. Actual whitespace after a
compound permits a descendant or an explicit combinator. A bar after a
type name starts a possible namespace qualification or column combinator.
A second bar requires another compound. `selector_complete` checks the
position at a list boundary. The opening bracket and pseudo function
tokens stand for entire components here. The caller must validate their
contents, pseudo names, namespace bindings and nesting context.
The proof covers classification of every token kind and all 182
combinations of the 14 positions and 13 input classes.

`advance_selector` adds namespace resolution and diagnostics to the
position check. Initialize `CssSelectorCursor` with the starting position
and any token from the input. The first type name replaces that token.
In `a||b`, no prefix needs a binding. In `a|b` and `a|*`, resolve `a`
when reading the local name or wildcard. An unbound prefix reports the
original name token, even with comments on either side of the bar.
Any invalid position reports the current token.

`pseudo_step` checks one fixed role at a time. Start with `Real`.
The flags record two colons, functional notation and whether the
argument grammar excludes pseudo-elements. A successful step returns
the subject for the next pseudo. For example, `::before::marker` goes
through `Generated` to `Leaf`, while `::before::before` fails on the
second step. `Backed` represents the element-backed pseudo-elements in
the inventory. A real-only step preserves its incoming subject, even
when a logical combination inherits restrictions from a pseudo-element.
Checking a function's form leaves validation of its arguments to the
enclosing grammar.

Pass `read_pseudo` the identifier or function token following the colons.
Set `double` to `false` for one colon and `true` for two. For example,
`:before` and `::before` use the same identifier with different flags.
The WebKit compatibility rule accepts a double-colon identifier beginning
with decoded `-webkit-`, irrespective of the length of the suffix. It
does not extend to functions. A single-colon `:-webkit-autofill` uses
the fixed alias. Function names exclude the opening parenthesis during
lookup. Every error keeps the original token including that parenthesis.
The caller supplies the subject and two independent flags. Inside
`:has()`, set both `real_only` to exclude pseudo-elements and
`inside_has` to reject another `:has()`. Propagate both flags through
nested functions.

Fold `argument_step` over the tokens inside the parentheses, then call
`argument_complete`. Start in `Direction` for `:dir()`, `Language` for
`:lang()` or `Highlight` for `::highlight()`. Whitespace and comments
preserve the current state. An invalid step stays invalid.

The [language rules](https://www.w3.org/TR/2026/WD-selectors-4-20260122/#linguistic-pseudos)
allow any single identifier for direction and require one or more
comma-separated identifiers or strings for language. A bare `*` fails
where `"*"` or `\*` succeeds. A highlight takes one
[custom identifier](https://www.w3.org/TR/css-values-4/#custom-idents).
Exclude `default` and the [Cascade Level 5 keywords](https://www.w3.org/TR/css-cascade-5/#defaulting-keywords)
`initial`, `inherit`, `unset`, `revert` and `revert-layer` after escape
decoding and ASCII case folding.

Pass `n_term` the byte span of an identifier starting at the `n` or the
unit of a dimension. Exclude the coefficient and any leading sign.
The three results distinguish `n`, `n-` and `n-` followed by one or more
digits. Every other spelling returns `None`. Lean decodes the suffix to
a list. Rust checks one decoded point at a time without allocating or
converting the digits to a machine integer. Only ASCII digits count.

`anb_token` classifies one token from the source. It reads a raw sign
and digits to distinguish integer tokens from decimals and exponents.
`Bare` covers the three identifier forms above. `Scaled` covers a leading
minus in the identifier or an integer coefficient in a dimension.
The distinction matters after a separate leading plus. A comment can
intervene before a bare term. Whitespace there is an error.

Start `anb_step` in `CssAnb::Start` and supply the original tokens
inside the parentheses. Check completion before the closing boundary.
Set `allow_filter` for `:nth-child()` and `:nth-last-child()`. Clear it
for `:nth-of-type()` and `:nth-last-of-type()`. Both `AfterN` and `Done`
pass `anb_complete`. Only `AfterN` allows an optional offset. For example,
`2n - 3` and `2n- 3` both require a signless integer at the end.
Stop at `Invalid` or `Filter`. The latter consumes the identifier `of`
and requires a separate nonempty selector list that excludes
pseudo-elements. The formula checker leaves that list to its caller.

`advance_member` combines position, namespace resolution and pseudo
restrictions for one token of a complex or relative selector. Start a
fresh member for each list item. After a pseudo-element, only permitted
pseudos can follow, without a combinator. In `::befor\65 :hover` the
space terminates the escape. A second space would make `:hover` a
descendant and the colon would fail. Enable the
[nesting selector](https://www.w3.org/TR/css-nesting-1/#nest-selector)
with `nesting`. An escaped ampersand remains an identifier in either mode.

On success the operation returns the updated member and the role of any
pseudo it just read. A function token requires a separate argument check.
An opening bracket requires an attribute check. Resume the member after
the component, then use `selector_complete` at a list boundary.

## Open

The enclosing validator still needs to connect these steps across
components, propagate contexts through selector-list arguments and
`of` filters, handle list recovery and validate the whole input.
