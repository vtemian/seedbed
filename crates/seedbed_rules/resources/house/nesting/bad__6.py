def first(rows):
    if rows:
        try:
            print(rows)
        except* ValueError:
            print(None)
