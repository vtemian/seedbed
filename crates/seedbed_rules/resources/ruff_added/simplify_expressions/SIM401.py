import sys
import typing
from typing import Dict, TYPE_CHECKING

d = {}
k = v = 1

if k in d:
    v = d[k]
else:
    v = 2

if k not in d:
    v = 2
else:
    v = d[k]

v = d[k] if k in d else 2
v = 2 if k not in d else d[k]
v = other[k] if k in other else 2
v = d[k] if k in d else other()

if k in d:
    v = d[k]
else:
    v = f()

if k in d:
    w = d[k]
else:
    v = 2

if k in d:
    v = d[k]
elif k:
    v = 2

if sys.platform in d:
    v = d[sys.platform]
else:
    v = 2

if k:
    pass
elif k in d:
    v = d[k]
else:
    v = 2


def annotated(a: dict, b: Dict[str, int], c: typing.Dict, e: "dict", *f: dict, **g):
    if k in a:
        v = a[k]
    else:
        v = 2
    if k in b:
        v = b[k]
    else:
        v = 2
    if k in c:
        v = c[k]
    else:
        v = 2
    if k in e:
        v = e[k]
    else:
        v = 2
    if k in f:
        v = f[k]
    else:
        v = 2
    if k in g:
        v = g[k]
    else:
        v = 2


def assigned():
    one, two = {}, dict()
    if k in one:
        v = one[k]
    else:
        v = 2
    if k in two:
        v = two[k]
    else:
        v = 2
    three: dict = make()
    if k in three:
        v = three[k]
    else:
        v = 2
    four = {}
    four = {}
    if k in four:
        v = four[k]
    else:
        v = 2
    five = {x: 1 for x in "a"} if k else {}
    if k in five:
        v = five[k]
    else:
        v = 2
    six = {} | {}
    if k in six:
        v = six[k]
    else:
        v = 2
    if (seven := {}):
        if k in seven:
            v = seven[k]
        else:
            v = 2
    eight = {}
    eight |= {}
    if k in eight:
        v = eight[k]
    else:
        v = 2


def later():
    if k in module_later:
        v = module_later[k]
    else:
        v = 2


module_later = {}

if a_very_long_name_of_a_key_that_pushes in d:
    a_very_long_name_of_a_variable_that_receives_the_value_of_the_lookup = d[a_very_long_name_of_a_key_that_pushes]
else:
    a_very_long_name_of_a_variable_that_receives_the_value_of_the_lookup = "a default"
