def expressions(rows):
    if rows:
        first = [row for row in rows if row if row != 1]
        second = lambda row: 1 if row else 2
        return first if second else rows
