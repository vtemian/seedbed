def outer(rows):
    if rows:
        print(rows)
    elif rows is None:
        if outer:
            print(outer)
    else:
        for row in rows:
            print(row)
