# Differences from ruff: pylint_calls

## bad-string-format-character

### a-delimiter-written-by-name

seedbed has no table of Unicode names, so it reads `\N{PERCENT SIGN}`, `\N{LEFT CURLY BRACKET}` and
`\N{RIGHT CURLY BRACKET}` in a format string as plain text. ruff decodes them to `%`, `{` and `}`
first. `"%\N{PERCENT SIGN}" % (x,)`.
