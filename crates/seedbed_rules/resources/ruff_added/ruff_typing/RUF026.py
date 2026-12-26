from collections import defaultdict
import collections

defaultdict(default_factory=int)
collections.defaultdict(default_factory=None)
collections.defaultdict(default_factory=lambda: 1, **{})
defaultdict(default_factory=f"x")
defaultdict(default_factory=-1)
defaultdict(default_factory=(x for x in []))
defaultdict(default_factory=x[1:2])
defaultdict(*[], default_factory=int)
x: "defaultdict(default_factory=int)"
x: "list[defaultdict(default_factory=int)]"
