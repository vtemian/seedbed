# Differences from the references

`make rules-corpus` compares every rule with the script or tool it replaces and fails on a
difference nobody has explained. This file explains the ones that are meant.

An entry is a second-level heading with the name of the rule, then one third-level heading for each
class of difference: a kebab-case name, and below it what the reference does, what the rule does and
why the rule is right, with one line of code that shows it. `tools/rules/expected.py` holds the
predicate that recognises the class, under the same rule and the same name. The tool fails when one
of the two has a name that the other lacks. A bug is fixed, never listed here.

## no-comments

The reference prints the comment alone. The rule says `comment: <text>`, so `REWORDED` in
`tools/rules/expected.py` puts that prefix on the reference's messages before the comparison.

### suppression-comment

The reference reports a suppression comment here and again in `check_noqa.py`. The rule leaves it
to `no-suppressions`, so that one comment is one finding.

`import os  # noqa: F401`
