# Differences from the references

`make rules-corpus` compares every rule with the script or tool it replaces and fails on a
difference nobody has explained. This file explains the ones that are meant.

An entry is a second-level heading with the name of the rule, then one third-level heading for each
class of difference: a kebab-case name, and below it what the reference does, what the rule does and
why the rule is right, with one line of code that shows it. `tools/rules/expected.py` holds the
predicate that recognises the class, under the same rule and the same name. The tool fails when one
of the two has a name that the other lacks. A bug is fixed, never listed here.

## function-size

### names-of-a-nested-definition

The reference skips a `def` or `class` nested below a statement, but enters one that is itself a
statement of the body and counts its local names for the outer function too. The rule counts the
names of the function's own scope, so a function holds the same number wherever its inner
definition sits. A lone inner function with these names was enough to report the outer one:

```python
def outer():
    def inner(): a = b = c = d = e = f = g = h = i = 0
```
