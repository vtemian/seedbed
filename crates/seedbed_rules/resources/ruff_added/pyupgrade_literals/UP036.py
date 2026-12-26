import sys
from sys import version_info

if sys.version_info < (3, 0):
    pass
elif sys.version_info > (3, 0):
    pass
elif sys.version_info >= (3, 100):
    pass

if x:
    pass
elif version_info[0] == 2:
    pass
else:
    if version_info.major == 3:
        pass

if sys.version_info == 4:
    pass
elif sys.version_info == 2:
    pass

if sys.version_info < (3, x):
    pass
elif sys.version_info == 2:
    pass

if sys.version_info == 300:
    pass

if sys.version_info[:2] < (3, 0, 300):
    pass

if sys.version_info < (300,):
    pass

if sys.version_info < ():
    pass

if sys.version_info <= (3,):
    pass

if sys.version_info[0] >= (3, 9):
    pass

if (3, 0) > sys.version_info:
    pass

v = 1 if sys.version_info < (3, 0) else 2
