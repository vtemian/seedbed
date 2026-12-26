import builtins
from builtins import list

for i in list((1, 2)): pass
for i in builtins.list((1, 2)): pass
for i in set((1, 2)): pass
