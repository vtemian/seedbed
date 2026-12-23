def outer(rows):
    try:
        if rows:
            print(1)
    except ValueError:
        if rows:
            print(2)
    else:
        if rows:
            print(3)
    finally:
        if rows:
            print(4)


def chosen(rows):
    match rows:
        case []:
            if chosen:
                print(5)
        case _:
            while rows:
                rows.pop()
