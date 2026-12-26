if x:
    List = 2
else:
    from typing import List
a: List[int]

try:
    from typing import Dict
except ImportError:
    Dict = dict
b: Dict[int, int]
