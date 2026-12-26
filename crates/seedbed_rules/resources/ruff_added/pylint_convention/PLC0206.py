import collections
from typing import Dict

ORCHESTRA = {"violin": "strings"}
TWICE = {"a": 1}
TWICE = {"b": 2}
input = {"a": 1}

for instrument in ORCHESTRA:
    print(ORCHESTRA[instrument])

for instrument in ORCHESTRA.keys():
    ORCHESTRA[instrument]

for key in TWICE:
    print(TWICE[key])

for key in input:
    print(input[key])

for key in (inline := {"x": 1}):
    print(inline[key])

for key in ((ORCHESTRA)):
    ORCHESTRA[key]

for (first), second in ORCHESTRA:
    ORCHESTRA[(first, second)]

for (
    wrapped
) in ORCHESTRA:
    ORCHESTRA[wrapped]

for key in ORCHESTRA:
    ORCHESTRA[key] = 1
    del ORCHESTRA[key]
    ORCHESTRA[key] += 1

for key in ORCHESTRA:
    ORCHESTRA[key][0]
    other[ORCHESTRA[key]]
    ORCHESTRA[other]

for key in ORCHESTRA:
    ORCHESTRA[key][0] = 1

for key in ORCHESTRA:
    def later():
        return ORCHESTRA[key]


def parameters(plain: dict, typed: Dict[str, int], untyped, *args, **kwargs):
    for a in plain:
        plain[a]
    for b in typed:
        typed[b]
    for c in untyped:
        untyped[c]
    for d in kwargs:
        kwargs[d]
    for e in args:
        args[e]


async def stream(values: dict):
    async for key in values:
        values[key]


def built():
    mapping = dict(a=1)
    annotated: dict = make()
    counted = collections.Counter()
    for key in mapping:
        mapping[key]
    for key in annotated:
        annotated[key]
    for key in counted:
        counted[key]
    for key in {"a": 1}:
        key


def variadics(*args: dict, **kwargs: int):
    for a in args:
        args[a]
    for k in kwargs:
        kwargs[k]
