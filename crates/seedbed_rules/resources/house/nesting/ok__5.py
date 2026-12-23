def outer(rows):
    if rows:
        def inner(row):
            if row:
                print(row)
        return inner


def local(rows):
    for row in rows:
        class Local:
            if row:
                size = 1
        print(Local)
