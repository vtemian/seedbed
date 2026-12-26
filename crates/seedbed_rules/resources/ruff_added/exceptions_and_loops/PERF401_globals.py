FOUND = None


def early():
    for one in STORE:
        print(STORE[one])
    for one in LATE:
        print(LATE[one])


def fill(rows):
    global FOUND, STORE
    FOUND = []
    STORE = {}
    for row in rows:
        FOUND.append(row + 1)
    for one in STORE:
        print(STORE[one])


def inner(rows):
    held = []

    def more():
        nonlocal held
        held = []
        for row in rows:
            held.append(row + 1)

    for row in rows:
        held.append(row + 2)
    return more


def late():
    for one in STORE:
        print(STORE[one])
    for one in LATE:
        print(LATE[one])


LATE = {}
