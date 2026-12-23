def outer(rows):
    for row in rows:
        with row:
            if row:
                print(row)
            elif rows:
                print(rows)
            else:
                while row:
                    print(None)
