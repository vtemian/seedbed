def before():
    myX = 1
    global myX
    myX = 2


def after():
    global yY
    yY = 1


def loop():
    for zZ in y:
        pass
    global zZ
    zZ = 2
    del zZ
    zZ = 3


def nested():
    if y:
        global aA
    aA = 1
