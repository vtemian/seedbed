# Differences from ruff: pyflakes_format

## percent-format-positional-count-mismatch

### a-delimiter-written-by-name

seedbed has no table of Unicode names, so it reads `\N{PERCENT SIGN}`, `\N{LEFT CURLY BRACKET}` and
`\N{RIGHT CURLY BRACKET}` in a format string as plain text. ruff decodes them to `%`, `{` and `}`
first. `"\N{PERCENT SIGN}s" % (x, y)`.

## percent-format-unsupported-format-character

### a-delimiter-written-by-name

seedbed has no table of Unicode names, so it reads `\N{PERCENT SIGN}`, `\N{LEFT CURLY BRACKET}` and
`\N{RIGHT CURLY BRACKET}` in a format string as plain text. ruff decodes them to `%`, `{` and `}`
first. `"%\N{PERCENT SIGN}" % (x,)`.

## string-dot-format-invalid-format

### a-delimiter-written-by-name

seedbed has no table of Unicode names, so it reads `\N{PERCENT SIGN}`, `\N{LEFT CURLY BRACKET}` and
`\N{RIGHT CURLY BRACKET}` in a format string as plain text. ruff decodes them to `%`, `{` and `}`
first. `"\N{LEFT CURLY BRACKET}}".format(1)`.
