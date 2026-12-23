def outer(rows):
    if rows:
        print(rows)
    else:
        print(None)
        if outer:
            print(outer)


def loop(rows):
    for row in rows:
        print(row)
    else:
        if rows:
            print(rows)
