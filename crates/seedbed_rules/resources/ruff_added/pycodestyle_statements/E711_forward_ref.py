import random
from typing import ForwardRef, List, ParamSpec, TypeVarTuple

import annotationlib

x = None
ForwardRef("list[x == None]")
ForwardRef(arg="(x == None)")
ForwardRef(random.random())
annotationlib.ForwardRef("(x == None)")
P = ParamSpec("P", bound="List[int]", default="(x == None)")
Q = ParamSpec("Q", default=List["(x == None)"])
Ts = TypeVarTuple("Ts", default="(x == None)")
y: List[ForwardRef("(x == None)")]
