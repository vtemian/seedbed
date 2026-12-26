import logging

if x:
    from logging import info

    info = 1
else:
    info("%s", 1, 2)

if y:
    from logging import error
else:
    error("%s", 1, 2)
